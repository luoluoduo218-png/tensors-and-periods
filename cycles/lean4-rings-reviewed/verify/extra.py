"""Build missing pinned Mathlib imports from local source only."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import re
import subprocess


def imports(path):
    return set(re.findall(r"^import\s+([A-Za-z0-9_.]+)", path.read_text(), re.M))


def module_file(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def parallel(graph, jobs, build):
    todo, running = dict(graph), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo:
            possible = sorted(m for m, deps in todo.items()
                              if m not in running and not any(d in todo for d in deps))
            for m in possible[:jobs-len(running)]:
                running[m] = pool.submit(build, m)
            if not running:
                raise RuntimeError(f"Unresolved import cycle {sorted(todo)}")
            ready = wait(list(running.values()), return_when=FIRST_COMPLETED).done
            for m, future in list(running.items()):
                if future in ready:
                    future.result()
                    del todo[m], running[m]


def fill(mathlib, cache, lean, work, env, roots, jobs):
    """Lean 4.19 selects one root per package. Link to cached objects.
    Compile only absent files. Never invoke git fetch, elan or lake.
    """
    cache.mkdir(parents=True, exist_ok=True)
    lib = mathlib/".lake/build/lib/lean"
    for path in (lib/"Mathlib").rglob("*.olean"):
        target = cache/path.relative_to(lib)
        if target.is_symlink() and not target.exists():
            target.unlink()
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(path.resolve())
        elif target.is_symlink() and target.resolve() != path.resolve():
            raise RuntimeError("Stale package overlay, pass --cache with an unused path")
    todo = {}

    def need(module):
        if not module.startswith("Mathlib.") or module in todo:
            return
        if (cache/module_file(module, ".olean")).is_file():
            return
        src = mathlib/module_file(module, ".lean")
        todo[module] = imports(src)
        for d in todo[module]:
            need(d)

    for root in roots:
        need(root)

    def build(module):
        src, out = module_file(module, ".lean"), module_file(module, ".olean")
        (work/src).parent.mkdir(parents=True, exist_ok=True)
        (work/src).write_bytes((mathlib/src).read_bytes())
        target = cache/out
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink() or target.exists():
            raise RuntimeError(f"Refusing to overwrite {target}")
        cmd = [str(lean), "-j2", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
               "-o", str(out), str(src)]
        p = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode:
            raise RuntimeError(f"Mathlib source {module}\n{p.stdout}")
        # Publish only the finished artifact. Keep the shared cache outside staging.
        temp = target.with_suffix(".olean.tmp")
        temp.write_bytes((work/out).read_bytes())
        temp.replace(target)
        print(f"Offline compile {module}", flush=True)

    print(f"Missing local Mathlib modules {len(todo)}", flush=True)
    parallel(todo, jobs, build)
