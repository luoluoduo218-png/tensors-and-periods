#!/usr/bin/env python3
"""Offline Lean 4.19 verification, with an isolated project build and kernel replay."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT/"verify"))
from extra import fill, imports, module_file, parallel

SHARE = Path.home()/".local/share/atg-lean"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
VERSION = "4.19.0"
LOCK = "24bc8a73cadbc495b462fb01e1ff7ccd4b62e0a22860710414ec4cae34e5d604"


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def first_folder(candidates):
    for p in candidates:
        if p and (p/"mathlib/Mathlib").is_dir():
            return p.resolve()
    raise RuntimeError("Provide the existing .lake/packages with --packages PATH")


def find_lean(request):
    # Use the actual compiler. An elan shim might install a missing toolchain.
    roots = [SHARE/f"lean-{VERSION}-darwin_aarch64",
             Path.home()/f".elan/toolchains/leanprover--lean4---v{VERSION}"]
    found = [p/"bin/lean" for p in roots]
    if shutil.which("lean"):
        found.append(Path(shutil.which("lean")))
    for lean in ([request] if request else found):
        if lean and lean.is_file() and (lean.resolve().parents[1]/"lib/lean/Init.olean").is_file():
            return lean.resolve()
    raise RuntimeError("Provide the matching toolchain's actual bin/lean with --lean PATH")


def run(cmd, cwd, env):
    p = subprocess.run([str(x) for x in cmd], cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0 and "PANIC" not in p.stdout, f"Failed {cmd}\n{p.stdout}")
    return p.stdout


def hashes(manifest, folder):
    entries = manifest.read_text().splitlines()
    for line in entries:
        code, name = line.split("  ", 1)
        require(digest(folder/name) == code, f"Source checksum mismatch {name}")
    return len(entries)


FOLDERS = ("Axis","Pad","Slots","ATG","Conv","Trace","Places","Phase","Ring")
SINGLE = ("Axis","Pad","Slots","CycleInputs","Conv","Trace","Places","Phase","Ring","Rings")


def graph(src):
    modules = {m: src/(m+".lean") for m in SINGLE}
    for folder in FOLDERS:
        modules.update({folder+"."+p.stem: p for p in (src/folder).glob("*.lean")})
    deps = {m: imports(p) for m,p in modules.items()}
    used = set()
    def visit(m):
        if m in used or m.startswith(("Mathlib.", "Lean.")):
            return
        require(m in deps, f"Missing module {m}")
        used.add(m)
        for x in deps[m]:
            visit(x)
    visit("Pad.Entry")
    require(not any(x in used for x in ("Pad.Wave","Pad.Fit","Pad.Positive",
            "Pad.Obstruction","Pad.Amplitude","Pad.Algebra","Slots.Control")),
            "A regression example reached the ring entry point")
    # Pad.Entry runs the ring proof. Independently trace the manuscript's
    # §3 bound from its own root, which must not import either endpoint.
    ring_used = used.copy()
    used.clear()
    visit("Pad.Manuscript")
    require("Pad.Entry" not in used and "Pad.Cycle" not in used and
            "Slots.FromFrame" not in used and "Slots.Ring" not in used,
            "Loop analysis leaked into small-edge proof")
    used.update(ring_used)
    visit("Pad")
    require(used == {m for m in modules if m.split(".")[0] in ("Pad","Slots","ATG","CycleInputs")}, "Changed upstream imports")
    controls = {"Pad", "Axis.Converse", "Axis.Independence", "Axis.Freedom", "Axis.Graded",
                "Axis.Vector","Axis.SquareTrial","Axis.ZeroScale","Pad.Fit","Slots.Control"}
    controls |= {"Axis.CellConverse","Axis.CellGraded","Axis.CellTrial","Axis.CellFreedom"}
    endpoints = {"Axis.CellCycle","Axis.CellFinal","Axis.Ring","Axis.Clean","Axis.Final","Axis.Entry","Pad.Entry","Pad.Cycle",
                 "Slots.FromFrame","Slots.Ring"}
    for entry in ("Axis.Main","Axis.Primary","Axis.Small","Axis.Minimal","Axis.SingleCut",
                  "Axis.Operations","Axis.FullSource","Axis.CellThird","Axis.CellStar",
                  "Axis.CellSigned","Axis.CellSmall","Axis.CellTablesField","Axis.CellLegacy","Axis.CellCycle"):
        used.clear()
        visit(entry)
        banned = controls.copy()
        if entry not in ("Axis.Main","Axis.CellCycle"):
            banned |= endpoints
        if entry not in ("Axis.Main","Axis.Small"):
            banned.add("Axis.Small")
        if entry in ("Axis.Operations","Axis.FullSource","Axis.Minimal"):
            banned.add("Axis.SingleCut")
        if entry in ("Axis.Operations","Axis.FullSource","Axis.SingleCut"):
            banned.add("Axis.Minimal")
        if entry not in ("Axis.Main","Axis.CellSmall"):
            banned.add("Axis.CellSmall")
        if entry in ("Axis.CellThird","Axis.CellSigned"):
            banned.add("Axis.CellStar")
        if entry == "Axis.CellStar":
            banned |= {"Axis.CellSigned","Axis.CellThird"}
        require(not used & banned, f"Leak into {entry} from {used & banned}")
    used.clear()
    visit("Axis")
    require(used == {m for m in modules if m.split(".")[0] in ("Axis","Pad","Slots","ATG","CycleInputs")},
            "Changed mixed-pole source graph")
    for entry, denied in [
        ("Ring.Main", {"Ring.Framework","Ring.Sharp","Ring.Window","Ring.Example","Ring.Square","Ring.Levels","Ring.AllBoxes","Phase","Trace.Manuscript"}),
        ("Conv.Polar", {"Ring.Main","Axis.CellCycle","Ring.Sharp","Phase.Choose","Trace.Sign"}),
        ("Trace.Absolute", {"Ring.Main","Conv.Polar","Axis.CellCycle","Phase.Choose"}),
        ("Ring.Sharp", {"Phase.Choose","Phase.Apply","Ring.Example","Ring.Consequences"}),
        ("Phase.Roots", {"Ring.Main","Ring.Square","Ring.Sharp","Ring.Example","Axis.CellCycle"}),
        ("Ring.Extension", {"Ring.Levels","Ring.Main","Ring.Sharp","Phase.Roots"}),
        ("Ring", {"Axis","Ring.Control","Ring.Crossing"})
    ]:
        used.clear()
        visit(entry)
        require(not used & (controls | denied), f"Unexpected dependency of {entry}: {used & (controls | denied)}")
    used.clear()
    visit("Rings")
    require(used == modules.keys(), f"Unreachable project sources {modules.keys()-used}")
    # This is a supplementary lexical check. The declaration and axiom
    # checks are done separately by Replay.lean and Audit.lean.
    for p in list(modules.values()) + [src/"Audit.lean"]:
        data = re.sub(r'".*?"|/-.*?-/|--[^\n]*', " ", p.read_text(), flags=re.S)
        bad = re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|extern|implemented_by|native_decide)\b", data)
        require(not bad, f"Forbidden source token {p.name} {bad}")
    return deps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--cache", type=Path, help="existing or new local overlay")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--reports", type=Path, help="copy generated evidence into a new folder")
    parser.add_argument("--reuse-base", type=Path,
                        help="reuse verified ATG objects after checking identical source files")
    parser.add_argument("--mutations", action="store_true", help="run expected-failure controls")
    parser.add_argument("--references", type=Path, help="original cached TeX and gitpath folder")
    parser.add_argument("--manuscript", type=Path, help="check original sac-cycles/README.md")
    args = parser.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    if args.reports is not None:
        require(not args.reports.exists(), "Choose a new report folder")
    env = os.environ.copy()
    env.update(GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="file", LEAN_NUM_THREADS="2",
               MATHLIB_NO_CACHE_ON_UPDATE="1", PYTHONDONTWRITEBYTECODE="1")
    lean = find_lean(args.lean)
    pkgs = first_folder([args.packages] if args.packages else [
        ROOT/".lake/packages", ROOT.parent/"lean4-real/.lake/packages",
        ROOT.parent/"lean4/.lake/packages"])
    overlay = (args.cache or SHARE/"slots-419"/"mathlib-c44e0c8").resolve()
    version = run([lean, "--version"], ROOT, env).strip()
    require(f"version {VERSION}," in version, version)
    require((ROOT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "lean-toolchain mismatch")
    manifest = ROOT/"lake-manifest.json"
    require(digest(manifest)==LOCK, "lake-manifest.json mismatch")
    stamps = hashes(ROOT/"verify/upstream.sha256", ROOT)
    require(stamps == 266, "Expected the complete upstream project")
    hashes(ROOT/"source.sha256", ROOT)
    require(run([lean,"--githash"], ROOT, env).strip() ==
            "6caaee842e9495688c1567e78c0e68dbb96942aa", "Different Lean source revision")
    packages = json.loads(manifest.read_text())["packages"]
    libs = []
    for pkg in packages:
        path = pkgs/pkg["name"]
        head = run(["git", "rev-parse", "HEAD"], path, env).strip()
        require(head == pkg["rev"], f"Wrong revision {pkg['name']} {head}")
        dirty = run(["git","--no-optional-locks","diff","--no-ext-diff","--name-only",
                     "HEAD","--","*.lean","lean-toolchain","lakefile.toml"], path, env)
        require(not dirty.strip(), f"Modified library sources {pkg['name']}\n{dirty}")
        lib = path/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in packages),
            "Pinned Mathlib missing")
    print(version, flush=True)
    print(f"Offline. {len(packages)} revisions and {stamps} source files verified.", flush=True)
    with tempfile.TemporaryDirectory(prefix="atg-rings-") as tmp:
        tmp = Path(tmp)
        src, build, log = tmp/"src",tmp/"build",tmp/"report"
        for p in [src,build,log]:
            p.mkdir()
        for directory in [*FOLDERS,"verify"]:
            shutil.copytree(ROOT/directory,src/directory)
        for item in [*(m+".lean" for m in SINGLE),"Audit.lean","lean-toolchain"]:
            shutil.copyfile(ROOT/item,src/item)
        deps = graph(src)
        roots = {d for items in deps.values() for d in items if d.startswith("Mathlib.")}
        paths = [build,overlay]
        todo = dict(deps)
        if args.reuse_base:
            supplied = args.reuse_base.resolve()
            base = supplied/".lake/build/lib/lean"
            for m in deps:
                if not m.startswith("ATG."):
                    continue
                f = module_file(m, ".lean")
                require(digest(src/f) == digest(supplied/f), f"Changed base {m}")
                require((base/module_file(m, ".olean")).is_file(), f"Missing base {m}")
                del todo[m]
            paths.append(base)
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths+libs)
        fill(pkgs/"mathlib",overlay,lean,tmp/"imports",env,roots,args.jobs)
        command = [lean,"-j2","-t0","-DwarningAsError=true","-DautoImplicit=false"]
        def compile_one(name):
            target = build/module_file(name,".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            result = run(command+["-o",target,module_file(name,".lean")],src,env)
            if name == "CycleInputs":
                (log/"prior.log").write_text(result)
            else:
                require(not result.strip(), f"Unexpected output {name}\n{result}")
        print(f"Isolated compilation of {len(todo)} out of {len(deps)} project modules.",flush=True)
        parallel(todo,args.jobs,compile_one)
        print("Compilation passed. Running audit and independent kernel replay.",flush=True)
        summary = [version, "Lean commit "+run([lean,"--githash"],src,env).strip(),
                   "Trust 0. Warnings are errors. Offline.",
                   f"Sources pinned {stamps}. Package revisions verified {len(packages)}.",
                   f"Built {len(todo)}. Reused {len(deps)-len(todo)}. Total {len(deps)}.",
                   *[f"PASS {m} "+("compiled" if m in todo else "reused") for m in sorted(deps)]]
        def slots_audit(_):
            info = run(command+["verify/SlotsAudit.lean"],src,env)
            require("PASS PROOF ATG.Cycle.Fine.Fields.triangle_of_frame" in info and
                    "PASS PREMISES SlotBridge.first_gap" in info and "PASS PROOF SlotBridge.Original.frame" in info and
                    "PASS PROOF SlotBridge.Propagation.result" in info and
                    "PASS PROOF SlotBridge.Volume.two_terms" in info and
                    info.count("PASS ")==29,
                    "Incomplete dependencies check")
            (log/"slots-audit.log").write_text(info)
        def audit(_):
            info = run(command+["Audit.lean"],src,env)
            for marker in ["PREMISES Quantitative.second_gap","PROOF Quantitative.second_gap",
                           "PREMISES Quantitative.corollary_padding","PROOF Quantitative.rrallow",
                           "PROOF Quantitative.Example.succeeds","PROOF ATG.Cycle.Fine.Fields.one_small_edge","PROOF SlotBridge.first_from_volume",
                           "TYPE ATG.Cycle.Fine.Fields.cycle_book",
                           "PROOF ATG.Cycle.Fine.Fields.triangle_corollary"]:
                require("PASS "+marker in info, "Missing audit "+marker)
            counts = {"BODY":5,"FIELDS":2,"PREMISES":9,"PROOF":30,"SPINE":19,"TYPE":5}
            for stage,num in counts.items():
                require(len(re.findall("^PASS "+stage+" ",info,re.M))==num,"Incomplete "+stage+" pass")
            (log/"audit.log").write_text(info)
            print("PASS 70 signature, premise, definition and proof checks",flush=True)
        def inputs(_):
            data = run(command+["verify/Inputs.lean"],src,env)
            require("SlotBridge.Original" in data and "SlotBridge.Frame" in data and "SlotBridge.EulerInputs" in data and
                    "Quantitative.Book2283" in data and "Quantitative.Corollary65" in data and
                    "Quantitative.EulerData" in data and "Quantitative.Fixed.padding" in data,
                    "Missing external input fields")
            (log/"inputs.log").write_text(data)
        def axis_audit(_):
            info = run(command+["verify/AxisAudit.lean"],src,env)
            counts = {"BODY":13,"FIELDS":1,"PREMISES":19,"PROOF":46,"SPINE":44}
            for stage,num in counts.items():
                require(len(re.findall("^PASS "+stage+" ",info,re.M))==num, "Incomplete Euler "+stage)
            for marker in ["FIELDS RimEuler.AllPairs.System","BODY RimEuler.AllPairs.ActiveTheorem",
                           "PREMISES RimEuler.AllPairs.printed","PROOF RimEuler.AllPairs.original_width",
                           "PROOF RimEuler.AllPairs.equation_four","PROOF RimEuler.AllPairs.original_forest",
                           "PROOF RimEuler.AllPairs.actual_cone","PROOF RimEuler.AllPairs.third",
                           "PROOF RimEuler.AllPairs.third_by_cone","PROOF RimEuler.Graded.arbitrary_value",
                           "SPINE RimEuler.AllPairs.arithmetic_data"]:
                require("PASS "+marker in info, "Missing Euler audit "+marker)
            (log/"axis-audit.log").write_text(info)
            print("PASS 123 Euler declaration checks",flush=True)
        def cell_audit(_):
            info = run(command+["verify/CellAudit.lean"],src,env)
            counts = {"BODY":9,"FIELDS":1,"PREMISES":21,"PROOF":34,"SPINE":58}
            for stage,num in counts.items():
                require(len(re.findall("^PASS "+stage+" ",info,re.M))==num, "Incomplete cells "+stage)
            for stage,words in [
               ("FIELDS","Diagram"),("BODY","ForestLaw EffectiveLaw SlotLaw base WideLaw lambda"),
               ("PREMISES","third third_by_cone original_width equation_four forest_zero printed cones"),
               ("PROOF","slot_sum actual_slot from_slot three_fields third_by_cone uniform_small "
                        "cycle_by_cone normalized_cycle Test.arbitrary Test.overlap_diagonal place_slot literal literal_by_cone"),
               ("SPINE","Diagram.mk SlotLaw third three_fields normalized_cycle")]:
                for word in words.split():
                    require(re.search(r"^PASS "+stage+" "+re.escape("RimEuler.Cells."+word)+"$",info,re.M),
                            "Missing cells audit "+word)
            (log/"cell-audit.log").write_text(info)
            print("PASS 123 mixed-pole declaration checks",flush=True)
        def axis_inputs(_):
            info = run(command+["verify/AxisInputs.lean"],src,env)
            for name in ["Quantitative.EulerData","RimEuler.Pin.slot","RimEuler.Graph.matchings",
                         "RimEuler.AllPairs.System","RimEuler.AllPairs.ForestTheorem",
                         "RimEuler.AllPairs.EffectiveTheorem","RimEuler.AllPairs.ActiveTheorem","RimEuler.Cells.poles","RimEuler.Cells.Diagram",
                         "RimEuler.Cells.ForestLaw","RimEuler.Cells.EffectiveLaw","RimEuler.Cells.SlotLaw",
                         "RimEuler.Cells.UnitObject","RimEuler.Cells.Formula",
                         "RimEuler.AllPairs.normalization", "RimEuler.AllPairs.core"]:
                require(name in info, "Missing Euler input "+name)
            (log/"axis-inputs.log").write_text(info)
        def case_tests(_):
            from cases import cases
            result = cases()
            for key, total in [("supports",2112),("matching cross-checks",47088),
                               ("forest determinants",38451),("signed increments",122256),
                               ("star calibrations",40752)]:
                require(f"PASS total {key}: {total}" in result,"Missing check "+key)
            (log/"cases.log").write_text(result)
            from intervals import intervals
            poles = intervals()
            require("mixed poles 10800, both signs 3660, nonzero effect of time 10560" in poles,
                    "Incomplete time-interval checks")
            (log/"intervals.log").write_text(poles)
            print("PASS exact integer and rational cases",flush=True)
        def rings(_):
            out = run(command+["verify/RingAudit.lean"],src,env)
            counts = {"PREMISES":21, "BODY":4, "FIELDS":3,"PROOF":41,"SPINE":50,"DIRECT":1}
            for key, total in counts.items():
                require(len(re.findall("^PASS "+key+" ",out,re.M))==total, "Incomplete ring "+key)
            for key in ("equation_two","equation_two_by_cone","formula13","real_roots","levels_by_types","Difference.all_boxes"):
                for group in ("PREMISES","PROOF","SPINE"):
                    require("PASS "+group+" RingPaper."+key+"\n" in out, "Missing check "+key)
            (log/"ring-audit.log").write_text(out)
            print(f"PASS {sum(counts.values())} ring checks",flush=True)
        def ring_inputs(_):
            data=run(command+["verify/RingInputs.lean"],src,env)
            for name in ["RingPaper."+w for w in ("FrameInput","SubsetInertia","Manuscript",
                   "Isolate.Source","Isolate.witnesses","OldTypes","levels_by_types","equation_two",
                   "Renumber.cycle_in_order","conv_integral","real_roots","formula13")]:
                require(name in data, "Missing expanded object "+name)
            (log/"ring-inputs.log").write_text(data)
            require(digest(src/"verify/manuscript.py")==
                    "29efcae5e78055a0a47ade3fbc9d37d28723d77daac6633a83a41e526ae7444d","Manuscript script mismatch")
            data = run([sys.executable,"-I","verify/manuscript.py"],src,env)
            require(len(data.splitlines()) == 10 and all(
                f"n={n:2d}   角点 {2**n:4d}" in data for n in range(3,13)), "Incomplete cube controls")
            (log/"ring-cases.log").write_text(data)
        def replay(_):
            out = run(command+["--run","verify/Replay.lean"],src,env)
            require("No local axioms." in out and f"Project modules {len(deps)}." in out and
                    "All replayed declarations checked for axioms." in out and
                    "KERNEL PASS Quantitative.Example.succeeds" in out and
                    "KERNEL PASS ATG.Cycle.Fine.Fields.one_small_edge" in out and
                    "KERNEL PASS RimEuler.AllPairs.third" in out and
                    "KERNEL PASS RimEuler.AllPairs.third_by_cone" in out and
                    "KERNEL PASS RimEuler.AllPairs.printed" in out and
                    "KERNEL PASS RimEuler.Graded.arbitrary_value" in out and
                    "KERNEL PASS RimEuler.Cells.literal_by_cone" in out and
                    "KERNEL PASS RimEuler.Cells.three_fields" in out and
                    "KERNEL PASS RimEuler.Cells.cycle_by_cone" in out and
                    "KERNEL PASS RimEuler.Cells.Test.arbitrary_with_anchor" in out,
                    "Incomplete replay")
            names=re.findall(r"^KERNEL PASS (.+)$",out,re.M)
            require(len(set(names))==len(names)==433 and
                    sum(s.startswith("RingPaper.") for s in names)==180,"Incomplete kernel replay list")
            (log/"replay.log").write_text(out)
        checks = {"ring":rings,"ring_inputs":ring_inputs,"axis":axis_audit,"cell":cell_audit,"audit":audit,"replay":replay,"inputs":inputs,
                  "slots":slots_audit,"external":axis_inputs,"cases":case_tests}
        parallel({k:set() for k in checks},min(args.jobs,3),lambda k: checks[k](k))
        (log/"build.log").write_text("\n".join(summary)+"\n")
        print((log/"replay.log").read_text(),end="",flush=True)
        if args.mutations:
            from mutations import check
            from slots_mutations import check as prior_checks
            from axis_mutations import check as axis_checks
            from ring_mutations import check as ring_checks
            ring_checks(command,src,env,log,min(args.jobs,4))
            require((log/"ring-mutations.log").read_text().count("REJECT ")==37,"Incomplete ring controls")
            axis_checks(command,src,env,log,min(args.jobs,4))
            require((log/"axis-mutations.log").read_text().count("REJECT ")==70,"Incomplete Euler controls")
            check(command,src,env,log,min(args.jobs,4))
            prior_checks(command,src,env,log)
        if args.references:
            from references import check_refs
            check_refs(args.references.resolve(),log)
        if args.manuscript:
            from references import check_manuscript
            check_manuscript(args.manuscript.resolve(),log)
        if args.reports:
            shutil.copytree(log,args.reports)
        print("PASS. Project intermediates were isolated. The shared toolchain is unchanged.")


if __name__ == "__main__":
    main()
