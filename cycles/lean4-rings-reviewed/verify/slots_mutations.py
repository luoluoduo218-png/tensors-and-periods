"""Expected-failure controls. Each mutant is a new local module.
A failing import, timeout or parse failure does not count as a pass.
"""
from pathlib import Path
import re
import subprocess


def check(command, src, env, log):
    controls = [
        ("wrong deletion sign", "Signs",
         "-((X.inc (insert a T) b).f (j+1+1))",
         "((X.inc (insert a T) b).f (j+1+1))"),
        ("forest bound before final cut", "Transfer",
         "(z : IsZero ((H D (-1)).obj (X.K (a::s) T)))",
         "(z : IsZero ((H D (-1)).obj (X.K s T)))"),
        ("top vanishing in place of source", "Comparison",
         "X.upper_total u s _ _ (by decide)", "u T 1 (by decide)"),
        ("interchanged guard rules", "FourMaps",
         "(fr.rule4 _ _ _ _ (join_nodup", "(fr.rule3 _ _ _ _ (join_nodup"),
        ("pin moved to the wrong endpoint", "GuardGeometry",
         "= .pin (close n) (T.duration", "= .pin 0 (T.duration"),
        ("equal-time ramification suppressed", "Orbit",
         "v.ramification (x + dt v q k) ((colour v k)⁻¹ * colour v j)", "(0 : ℝ)"),
        ("wrong sign for the closed kernel", "Defect",
         "))) + R.len.val N := by", "))) - R.len.val N := by"),
        ("guard applied one twist too low", "Original",
         "(R.slot F [a,b] ok).step F hg X", "(R.slot F [a,b] ok).step F hg (g.lower X)"),
        ("omitting the subtraction at the source corner", "Transport",
         "(insert a T) ≅ R.obj ((B.part a).lower (B.corner T))",
         "(insert a T) ≅ R.obj (B.corner T)"),
        ("surjection reversed", "Propagation",
         "  Nested.onto (inclusion W h z)",
         "  Nested.onto (A:=side W false) (B:=side W true) (inclusion W h z)"),
    ]
    messages = []
    for idx,(name,mod,a,b) in enumerate(controls,1):
        data = (src/f"Slots/{mod}.lean").read_text()
        if data.count(a) != 1:
            raise RuntimeError(f"Mutation no longer matches a unique location in {mod}")
        test = Path(f"Fault{idx}.lean")
        if mod == "Propagation":
            # Isolate the reversed arrow. Downstream declarations use
            # its exact endpoints and must not cause spurious errors.
            data = data.split("\ntheorem top (",1)[0]+"\nend SlotBridge.Propagation\n"
            (src/test).write_text(data)
            success = subprocess.run([*command,test],cwd=src,env=env,text=True,
                                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if success.returncode != 0 or success.stdout.strip():
                raise RuntimeError("Unchanged surjection did not pass\n"+success.stdout[:800])
        changed = data.replace(a,b)
        (src/test).write_text(changed)
        p = subprocess.run([*command,test],cwd=src,env=env,text=True,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        pattern = r"error: (?:application type mismatch|type mismatch|tactic .* failed|unsolved goals|"
        pattern += r"invalid field notation|invalid .+ notation|failed to synthesize|"
        pattern += r"unexpected type|function expected|declaration type mismatch)"
        m = re.search(pattern,p.stdout)
        if p.returncode != 1 or m is None or re.search(
                r"unknown module|unknown package|unknown identifier|unexpected token|unexpected end|"
                r"timed out|heartbeat|object file|unknown constant|import failed|maximum recursion",p.stdout):
            raise RuntimeError(f"Unexpected mutant result {name}\n{p.stdout[:1400]}")
        if mod == "Propagation" and (p.stdout.count("error:") != 1 or
                                     "side W false ≤ side W true" not in p.stdout):
            raise RuntimeError("Unexpected reversed arrow diagnostic\n"+p.stdout[:800])
        messages.append(f"REJECT {mod} / {name}\n  {m.group()}")
    # The deliberately smuggled premise is well-typed. It is the
    # signature dependency check, not the kernel, that must reject it.
    data = (src/"verify"/"SlotsAudit.lean").read_text().split("set_option maxHeartbeats")[0]
    data += """
def smuggled := @ATG.Cycle.Fine.Fields.cycle_of_separated
set_option maxHeartbeats 0 in
run_cmd do inspectOne ``smuggled true [] [``ATG.Cycle.Fine.Analytic.CohomologyLaws]
end SlotsAudit
"""
    test = Path("Leaked.lean")
    (src/test).write_text(data)
    p = subprocess.run([*command,test],cwd=src,env=env,text=True,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    message = "TYPE SlotsAudit.smuggled: forbidden dependency ATG.Cycle.Fine.Analytic.CohomologyLaws"
    if p.returncode != 1 or message not in p.stdout or p.stdout.count("error:") != 1:
        raise RuntimeError("Signature leak was not rejected as expected\n"+p.stdout[:1000])
    messages.append("REJECT Audit / recycled quotient hypotheses\n  "+message)
    # Even the previous finite-board formulation must be derived.
    changed = data.replace("@ATG.Cycle.Fine.Fields.cycle_of_separated",
                           "@SlotBridge.Frame.pin").replace(
                           "ATG.Cycle.Fine.Analytic.CohomologyLaws","SlotBridge.Frame")
    test = Path("LabelLeak.lean")
    (src/test).write_text(changed)
    p = subprocess.run([*command,test],cwd=src,env=env,text=True,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    message = "TYPE SlotsAudit.smuggled: forbidden dependency SlotBridge.Frame"
    if p.returncode != 1 or message not in p.stdout or p.stdout.count("error:") != 1:
        raise RuntimeError("Labelled frame leak was not rejected as expected\n"+p.stdout[:1000])
    messages.append("REJECT Audit / recycled finite-board rules\n  "+message)
    (log/"slots-mutations.log").write_text("\n".join(messages)+"\n")
    print(f"PASS {len(messages)} prior controls rejected",flush=True)
