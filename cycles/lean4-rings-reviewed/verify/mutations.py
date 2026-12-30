"""Expected mathematical failures for the quantitative bridge.
Compile a matched clean prefix first. Errors must occur in the expected
target declaration. Syntax, import, resource and unknown-name failures
are rejected. Adversarial but well-typed aliases exercise the audit.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess


CASES = [
    ["thickness uses wrong exponent","Balance","exp (-(t/2)) * p g t","exp (t/2) * p g t","undo_balance","theorem undo_input"],
    ["endpoint constant used at the centre","Room","Room (3/2) T (ray d T)","Room 1 T (ray d T)","room (d","theorem unit_fails"],
    ["gap between half-lines removed","Room","if d then Iic (T-1) else Ici (T+1)","if d then Iic T else Ici T","room_iff","theorem room (d"],
    ["frequency sign reversed","Harmonic","transform (D.rep z) f (Complex.I * D.freq z)","transform (D.rep z) f (-Complex.I * D.freq z)","packet_balanced","theorem packet_seam"],
    ["missing uniform normalization","Harmonic","(Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t, mode","(1:ℝ) • ∑ g, ∫ t, mode","packet_balanced","theorem packet_seam"],
    ["missing matrix inverse","Book","(D.rep z p.2)⁻¹ i j ∂volume","(D.rep z p.2) i j ∂volume","book_packet","def BookMatch"],
    ["measure not normalized","Uniform","ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ • Measure.count","ENNReal.ofReal (Fintype.card G : ℝ) • Measure.count","dg_probability","theorem dg_singleton"],
    ["Artin shift reversed","Corollary","Complex.exp ((s-1/2)*p.1)","Complex.exp ((s+1/2)*p.1)","integralF_strip","theorem integralF_jet"],
    ["derivative one instead of zero","Direct","(F.vanishes z) 0 (Nat.zero_lt_of_lt","(F.vanishes z) 1 (Nat.zero_lt_of_lt","at_occurrence","theorem direct"],
    ["opposite translation","Written","|iteratedDeriv n (P g) (T+x)| ≤","|iteratedDeriv n (P g) (x-T)| ≤","written_iff","def WrittenAt"],
    ["derivative loss removed","Interpolation","C j * exp (a * |T|) * paperSize a (j+k) f","C j * exp (a * |T|) * paperSize a j f","Output.bound","end Quantitative"],
    ["left kernel sign","Tail","1/(b+u) + 1/(b-u)","1/(b-u) + 1/(b-u)","tail_integral","theorem factor_pos"],
    ["allow endpoint output decay","Tail","Integrable (envelope b u) ↔ |u| < b","Integrable (envelope b u) ↔ |u| ≤ b","tail_iff","theorem left_tail"],
    ["allow endpoint input decay","Limits","atTop (𝓝 0) ↔ a < 1/2","atTop (𝓝 0) ↔ a ≤ 1/2","right_rate","theorem left_rate"],
    ["translation sign of first mass","Mass","(h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| - T/2)","(h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| + T/2)","Output.masses","theorem Output.combined"],
    ["translation sign of second mass","Mass","(h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| + T/2)","(h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| - T/2)","Output.masses","theorem Output.combined"],
    ["left and right coefficients interchanged","Ray","if d then exp (-(b+u))/(b+u) else","if d then exp (-(b-u))/(b-u) else","ray_integral","theorem worst_pos"],
    ["order weakened backwards","Padding","(hk : k ≤ B.k)\n    (d","(hk : B.k ≤ k)\n    (d","Fixed.field","def Fixed.padding"],
    ["control off by one","Order","def index (k : ℕ) := k - 1","def index (k : ℕ) := k - 2","first_index","theorem selected_order"],
    ["same sign in switch","Switch","I.lift d hf.neg","I.lift d hf","Interpolate.switch","theorem Interpolate.four"],
    ["two switches on same side","Switch","I.switch hf e false","I.switch hf e true","Interpolate.four","/-- Vol. I"],
    ["incorrect chord endpoint","Incident","i.val = j.val + 2 then","i.val = j.val + 1 then","incident_bound","theorem Fixed.charges"],
    ["wrong incoming rim charge","Incident","r i + r (prev n i)","r i + r i","incident_bound","theorem Fixed.charges"],
    ["reversed pulse rotation","Amplitude","pair (x+4) (amplitude x f).im","pair (x-4) (amplitude x f).im","built","def price"],
    ["arbitrary-order derivative lost","Transfer","(|C j| * paperSize a (j+k) f) := by","(|C j| * paperSize a k f) := by","output_jet","theorem Interpolate.full_lift"],
    ["incorrect simultaneous rank","Joint","max 2 (B.k + k)","max 2 (B.k + k - 1)","Interpolate.joint","theorem joint_bound"],
    ["wrong opposite endpoint exponent","Trade","|(seam G).ν y| ≤ c*R^3","|(seam G).ν y| ≤ c*R^2","Fixed.trade","theorem two_end_trade"],
    ["loss of one endpoint in allowance","Pieces","cheap y r ∧ cheap z r := by","cheap y 0 ∧ cheap z r := by","split_cheap","theorem pick_parts"],
    ["one wide budget counts just one incidence","ShiftWidth","(w0 : ∀ j, r+r ≤ w j)","(w0 : ∀ j, r ≤ w j)","regular_width","def flat"],
    ["wrong direction of lower section inequality","Bracket","(Function.update x i (x i-y)) ≤ hzero R w x","(Function.update x i (x i-y)) ≥ hzero R w x","hzero_sub","theorem bracket"],
    ["add instead of subtract positive part","Bracket","D.fourier (x i-u) = 0","D.fourier (x i+u) = 0","bracket","end Quantitative"],
    ["missing energy half","Variation","quadratic D y = packetNorm D y ^ 2 / 2","quadratic D y = packetNorm D y ^ 2","energy_norm","theorem energy_bound"],
    ["missing small edge factor","SectionThree","(mul_le_mul_of_nonneg_left hi hC.le)","(mul_le_mul_of_nonneg_left (hm i) hC.le)","small_edge","end Quantitative"],
    ["reverse claimed signed correction","Small","|χ R w x - s * intrinsic D w x| ≤","|χ R w x + s * intrinsic D w x| ≤","squeeze_bound","end Quantitative"],
]


def run(command,src,env,name,body):
    p = Path(name+".lean")
    (src/p).write_text(body)
    return subprocess.run([*command,p], cwd=src, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)


def trial(command,src,env,num,case):
    name, mod, old, new, target, stop = case
    base = (src/"Pad"/(mod+".lean")).read_text()
    if base.count(stop) != 1:
        raise RuntimeError("End of test is ambiguous "+name)
    source = base.split(stop)[0]
    suffix = "\nend Quantitative\n"
    if mod in ("Corollary","Uniform"):
        suffix = "\nend\n"+suffix
    if mod == "Amplitude":
        suffix = "\nend Quantitative.Example\n"
    if source.count(old) != 1 or old == new or target not in source:
        raise RuntimeError("Stale mutation "+name)
    key = "PadControl"+str(num)
    clean = run(command,src,env,key,source+suffix)
    if clean.returncode or clean.stdout.strip():
        raise RuntimeError("Clean prefix rejected "+name+"\n"+clean.stdout[:1200])
    mutant = source.replace(old,new)
    prefix = re.search(r"^(?:@\[simp\] )?(?:theorem|instance) "+re.escape(target),mutant,re.M)
    if not prefix:
        raise RuntimeError("Missing mutation target "+target)
    start = mutant.count("\n",0,prefix.start())+1
    end = len(mutant.splitlines())
    p = run(command,src,env,key,mutant+suffix)
    errors = re.findall(r"^"+key+r"\.lean:(\d+):(\d+): error: (.*)$",p.stdout,re.M)
    fatal = r"unknown module|unknown package|unknown identifier|unexpected token|unexpected end|"
    fatal += r"timed out|heartbeat|object file|unknown constant|import failed|maximum recursion|"
    fatal += r"invalid 'end'|parser error|unterminated comment"
    triggers = r"application type mismatch|type mismatch|tactic .* failed|unsolved goals|"
    triggers += r"unexpected type|declaration type mismatch|linarith failed|omega could not|"
    triggers += r"no goals to be solved|invalid field notation"
    if (p.returncode != 1 or not errors or re.search(fatal,p.stdout,re.I)
            or not start <= int(errors[0][0]) <= end or not re.match(triggers,errors[0][2],re.I)):
        raise RuntimeError(f"Unexpected result {name}, expected {start}–{end}\n{p.stdout[:1600]}")
    line,col,kind = errors[0]
    return f"REJECT {mod}.{target.split()[0]} / {name}\n  Clean prefix PASS. {mod}.lean:{line}:{col} {kind}"


def check(command,src,env,log,jobs=3):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        cases = [pool.submit(trial,command,src,env,num,case) for num,case in enumerate(CASES,1)]
        messages = [task.result() for task in cases]
    messages += leaks(command,src,env)
    (log/"mutations.log").write_text("\n".join(messages)+"\n")
    print(f"PASS {len(messages)} padding controls rejected",flush=True)

def leaks(command,src,env):
    base = (src/"Audit.lean").read_text().split("set_option maxHeartbeats",1)[0]
    # The carrier of the bad premise is first checked on its own. Only
    # then do we demand an error from the dependency or binder checker.
    base += """
variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}

structure Hidden (D : Spectrum G Ω) : Prop where
  nested : ∃ B : Control D, Nonempty (Padding B)
def smuggled (h : Hidden D) := h

def disguised (D : Spectrum G Ω) : Prop := ∀ x, ∃ y, Allowance D x y
def extra (H : VolumeI D) (_ : disguised D) := H

def paid (D : Spectrum G Ω) :=
  ∀ x : Signed G, ∃ y, D.fourier y = D.fourier x ∧ cheap y 1

def recycled := @ATG.Cycle.Fine.Fields.cycle_book
"""
    end = "\nend PaddingAudit\n"
    clean = run(command,src,env,"CleanPremises",base+end)
    if clean.returncode or clean.stdout.strip():
        raise RuntimeError("Premise control is not well typed\n"+clean.stdout[:1000])
    checks = [
        ("nested old structure","inspectOne ``smuggled true [] [``Padding] true",
         "PREMISES PaddingAudit.smuggled: forbidden dependency ATG.Cycle.Fine.Analytic.Padding"),
        ("aliased allowance","inspectOne ``extra true [] [``Allowance] true",
         "PREMISES PaddingAudit.extra: forbidden dependency ATG.Cycle.Fine.Analytic.Allowance"),
        ("extra assumption","spine ``extra [`sort,`sort,``Group,``Fintype,``Spectrum,``VolumeI]",
         "PaddingAudit.extra: binder heads changed"),
        ("recycled mass estimate","inspectOne ``paid false [] [``cheap]",
         "BODY PaddingAudit.paid: forbidden dependency ATG.Cycle.Fine.Analytic.cheap"),
        ("recycled ring theorem","inspectOne ``recycled false [] [``cycle_book]",
         "BODY PaddingAudit.recycled: forbidden dependency ATG.Cycle.Fine.Fields.cycle_book"),
    ]
    messages = []
    for idx,(name,body,expected) in enumerate(checks):
        data = base+"\nset_option maxHeartbeats 0 in\nrun_cmd do "+body+end
        p = run(command,src,env,"Leak"+str(idx),data)
        if p.returncode != 1 or expected not in p.stdout or p.stdout.count("error:") != 1:
            raise RuntimeError(f"Unexpected premise diagnostic {name}\n"+p.stdout[:1000])
        messages.append("REJECT Audit / "+name+"\n  Clean PASS. "+expected)
    return messages
