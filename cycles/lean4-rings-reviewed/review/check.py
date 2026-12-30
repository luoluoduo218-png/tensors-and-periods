#!/usr/bin/env python3
"""Independent additional checks. Offline. For a full clean build see verify.py."""
from pathlib import Path
import argparse, tempfile, json, os, sys, subprocess, shutil, re
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base))
import verify as v
def check(ok,reason):
    if not ok: raise RuntimeError(reason)
def invoke(args,cwd,env):
    r=subprocess.run(list(map(str,args)),cwd=cwd,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,text=True)
    check("PANIC" not in r.stdout and "warning:" not in r.stdout,r.stdout[-900:])
    return r
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--packages",type=Path)
    p.add_argument("--objects",type=Path,help="reuse objects of this exact revised build")
    p.add_argument("--lean",type=Path)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--reports",type=Path,required=True)
    a=p.parse_args()
    check(a.jobs>0 and not a.reports.exists(),"need positive jobs and new reports folder")
    lean=v.find_lean(a.lean)
    pk=v.first_folder([a.packages] if a.packages else [base.parent/"lean4-real/.lake/packages",base/".lake/packages"])
    e=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_ALLOW_PROTOCOL="file",LEAN_NUM_THREADS="2")
    check(v.run([lean,"--githash"],base,e).strip()=="6caaee842e9495688c1567e78c0e68dbb96942aa","Lean 4.19.0 required")
    check(v.hashes(base/"source.sha256",base)==361,"Unexpected manifest")
    check(v.digest(base/"lake-manifest.json")==v.LOCK,"Package lock changed")
    libs=[]
    for i in json.loads((base/"lake-manifest.json").read_text())["packages"]:
        loc=pk/i["name"]
        check(v.run(["git","rev-parse","HEAD"],loc,e).strip()==i["rev"],i["name"])
        check(not v.run(["git","--no-optional-locks","diff","--no-ext-diff","--name-only","HEAD","--","*.lean","lakefile.toml","lean-toolchain"],loc,e).strip(),i["name"])
        lib=loc/".lake/build/lib/lean"
        if lib.is_dir():libs.append(lib)
    overlay=v.SHARE/"slots-419"/"mathlib-c44e0c8"
    with tempfile.TemporaryDirectory(prefix="review-") as tmp:
        folder=Path(tmp)
        src=folder/"src"
        src.mkdir()
        for line in (base/"source.sha256").read_text().splitlines():
            _,name=line.split("  ",1)
            (src/name).parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(base/name,src/name)
        dep=v.graph(src)
        check(len(dep)==338,"Graph differs")
        build=a.objects.resolve() if a.objects else folder/"build"
        e["LEAN_PATH"]=os.pathsep.join(map(str,[build,overlay]+libs))
        command=[lean,"-j2","-t0","-DautoImplicit=false","-DwarningAsError=true"]
        if not a.objects:
            roots={t for deps in dep.values() for t in deps if t.startswith("Mathlib.")}
            v.fill(pk/"mathlib",overlay,lean,folder/"imports",e,roots,a.jobs)
            def make(name):
                f=build/v.module_file(name,".olean")
                f.parent.mkdir(parents=True,exist_ok=True)
                out=v.run(command+["-o",f,v.module_file(name,".lean")],src,e)
                check(name=="CycleInputs" or not out.strip(),name)
            v.parallel(dep,a.jobs,make)
        check(all((build/v.module_file(m,".olean")).is_file() for m in dep),"Missing object")
        inspector=(base/"review/Inspect.lean").read_text()
        (src/"Inspect.lean").write_text(inspector)
        log=v.run(command+["Inspect.lean"],src,e)
        check("PASS audited dependencies" in log and "sorryAx" not in log and "warning:" not in log,"audit failed")
        rows=log.splitlines()
        rec=[s for s in rows if s.startswith("FIELDS ")]
        arg=[s for s in rows if s.startswith("ARGS ")]
        clos=[s for s in rows if s.startswith("CLOSURE ")]
        check(len(rec)==13 and sum(len(t.split())-2 for t in rec)==74,"structure coverage")
        check(len(arg)==len(clos)==34 and sum(len(t.split())-2 for t in arg)==639,"binder coverage")
        targets={t.split()[1] for t in arg}
        check(len(targets)==34 and {t.split()[1] for t in clos}==targets,"input coverage")
        ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
        check(len(ax)==36 and targets.issubset({n for n,_ in ax}) and all(set(v.split(", "))<=
              {"propext","Classical.choice","Quot.sound"} for n,v in ax),"unexpected axiom list")
        compact="\n".join(s for s in rows if not s.startswith("CLOSURE "))+"\n"
        result={"inspect.log":compact,"closures.log":"\n".join(clos)+"\n"}
        print("PASS 34 endpoints, 639 binders, 74 fields, 36 axiom reports",flush=True)
        rejection=[]
        def fault(name,good,bad,token):
            f=src/"Challenge.lean"
            f.write_text(good)
            original=invoke(command+[f.name],src,e)
            check(original.returncode==0,original.stdout[-800:])
            f.write_text(bad)
            attacked=invoke(command+[f.name],src,e)
            s=attacked.stdout
            check(attacked.returncode==1 and token in s and "error:" in s and not
                  re.search(r"unused variable|problem is stuck|unknown (module|identifier|constant|package)|timed out|heartbeat|unexpected token|import failed",s),
                  name+"\n"+s[:640])
            rejection.append("REJECT "+name+"\n  Clean PASS. "+next(t for t in s.splitlines() if "error:" in t))
        charges=(src/"Slots/Payments.lean").read_text()
        early=charges.split("private theorem capped")[0]+"\nend Orbit\nend SlotBridge\n"
        fault("drop the equal-time term",early,early.replace("then extra i j else 0","then 0 * extra i j else 0"),"type mismatch")
        typed=charges.replace("lt_irrefl _ lt","lt_irrefl x lt")
        fault("admit coincident times",typed,typed.replace("→ y < x","→ y ≤ x"),"type mismatch")
        proof=(src/"Ring/Review.lean").read_text()
        fault("double the price of deletion",proof,proof.replace("lambda W * mass P * poly","2 * lambda W * mass P * poly"),"type mismatch")
        core=inspector.split("set_option maxHeartbeats")[0]
        good=core+"set_option maxHeartbeats 0 in\nrun_cmd do guardInputs (← getEnv) "+chr(96)+"RingPaper.equation_two\nend Fresh\n"
        bad=good.replace("let xs ← walk env seed","let xs ← walk env (seed.push "+chr(96)+"RingPaper.Manuscript)")
        fault("feed Manuscript to input scanner",good,bad,"answer or derived input")
        result["controls.log"]="\n".join(rejection)+"\n"
        a.reports.mkdir(parents=True)
        for key,s in result.items():(a.reports/key).write_text(s)
        print("PASS 4 independent controls rejected")
if __name__=="__main__":main()

