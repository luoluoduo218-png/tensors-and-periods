"""Each wrong statement is tested after the identical clean prefix."""
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess

CASES = [
    ["exchange noncommuting factors","Conv/Fourier","fourier_conv","D.fourier b z * D.fourier a z :=","D.fourier a z * D.fourier b z :="],
    ["exchange the inner factors","Conv/Algebra","conv_assoc","conv a (conv b c) :=","conv a (conv c b) :="],
    ["wrong group action in the integrand","Conv/Integral","conv_integral","g)).val (t-p.1) ∂volume.prod","g⁻¹)).val (t-p.1) ∂volume.prod"],
    ["lost polarization factor","Conv/Polar","polar_summand","(D.fourier b z)^2)/2","(D.fourier b z)^2)/4"],
    ["wrong translation phase","Conv/Shift","coeff_shift","Complex.exp (Complex.I * ((D.freq z : ℂ) * (s : ℂ))) * coeff","Complex.exp (-Complex.I * ((D.freq z : ℂ) * (s : ℂ))) * coeff"],
    ["reversed time mass","Conv/Integral","nu_conv","= Paper.nu a * Paper.nu b","= Paper.mu a * Paper.nu b"],
    ["adjoint omitted","Trace/Flip","fourier_flip","(D.fourier a z)ᴴ :=","(D.fourier a z) :="],
    ["reverse without conjugation","Trace/Orientation","term_backwards","= star (complexTerm D x z)","= (complexTerm D x z)"],
    ["wrong subtractive sign","Trace/Sign","subtractive_correction","(n+3+1) * s","(n+3) * s"],
    ["phase at wrong endpoint","Phase/Matrix","closing","mat w E θ 0 (close n) =","mat w E θ (close n) 0 ="],
    ["lost full-turn sign","Phase/Expand","det_expansion","2*(-1:ℝ)^(n+2)*Real.sqrt","2*(-1:ℝ)^(n+3)*Real.sqrt"],
    ["positive phase parity reversed","Phase/Choose","positive_iff","T = 2*(-1:ℝ)^(n+3)*Real.sqrt","T = 2*(-1:ℝ)^(n+2)*Real.sqrt"],
    ["impossible zero allowance bound","Ring/Window","odd_window","j ≠ (k:ℤ)+1 → Gone","j ≠ (k:ℤ)+2 → Gone"],
    ["missing perfect matching","Ring/Parity","square","+ E 0 * E 2 + E 1 * E 3","+ E 0 * E 2 - E 1 * E 3"],
    ["forget to reverse the third edge","Ring/Sharp","two_paths","(conv (x 3) (flip (x 2)))","(conv (x 3) (x 2))"],
    ["double the correction","Ring/Square","fourth_sum","= 2 * quadratic D (conv a b)","= 4 * quadratic D (conv a b)"],
    ["wrong direction of energy inequality","Ring/Square","formula12","quadratic F.spectrum (conv p q) ≤ quadratic","quadratic F.spectrum (conv p q) ≥ quadratic"],
    ["drop the factor two","Ring/Sharp","formula13","≤ 2 * Real.sqrt (∏ i, costs F.spectrum","≤ 1 * Real.sqrt (∏ i, costs F.spectrum"],
    ["wrong middle length","Ring/Degrees","even_length","altA E + altB E - (-1:ℝ)^k*T)","altA E + altB E + (-1:ℝ)^k*T)"],
    ["odd case has two signs","Ring/Degrees","odd_length","degreeLength W X k - degreeLength W X","degreeLength W X k + degreeLength W X"],
    ["double the trace in (1)","Ring/Consequences","equation_one","polar F.spectrum (conv (conv (x 0)","2 * polar F.spectrum (conv (conv (x 0)"],
    ["support assigned to a wrong sign","Ring/Isolate","node_card","(node F j t).card = F.mult j t","(node F j t).card = F.mult j (-t)"],
    ["pretend each zero is simple","Ring/Wave","wave_trace","2 * (F.mult j ω:ℝ) * Real.cos (ω*s)","2 * (1:ℝ) * Real.cos (ω*s)"],
    ["wrong matching sign in row six","Ring/Rows","row6","-2 * (F.mult j ω:ℝ)^3","2 * (F.mult j ω:ℝ)^3"],
    ["impossible multiplicity shift","Ring/Inflate","order","= B.mult (d.index j) t :=","= B.mult (d.index j) t + 1 :="],
    ["omit old coefficients in upper zero sum","Ring/Extension","trace_complex","= complexTrace F.spectrum x :=","= 0 :="],
    ["multiply the lifted mass","Places/Arch","mass_lift","= mass P :=","= 2 * mass P :="],
    ["forget a change of orientation","Ring/Crossing","test1","= flip (X.profile","= (X.profile"],
    ["change the sign of the correction","Ring/Main","of_formula","poly X F.spectrum univ - T X F","poly X F.spectrum univ + T X F"],
    ["forget the real part exchange","Ring/Main","of_formula","T X F = (∑' z, onZeros X F z).re","T X F = (∑' z, onZeros X F z).im"],
    ["reverse the signed-box correction","Ring/AllBoxes","all_boxes","-lambda W * polar F.spectrum (path step)","lambda W * polar F.spectrum (path step)"],
]


def compile_trial(cmd,src,env,name,body):
    filename = name + ".lean"
    (src/filename).write_text(body)
    return subprocess.run([*cmd,filename],cwd=src,env=env,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def prefix(src,case):
    label, mod, theorem, old, new = case
    base = (src/(mod+".lean")).read_text()
    marker = "theorem "+theorem+" "
    if base.count(marker)!=1:
        raise RuntimeError("Stale theorem "+theorem)
    start = base.index(marker)
    end = base.index("\n\n",start)
    head = base[:end]

    stack = []
    for line in head.splitlines():
        if line.startswith(("namespace ","section ")):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop()!=line.split()[1]:
                raise RuntimeError("Namespace "+label)
    bound = head.index("def Manuscript") if mod=="Ring/Main" else start
    if head[bound:].count(old)!=1 or old==new or "\n" in old+new:
        raise RuntimeError(f"Nonunique change {label}: {head[bound:].count(old)}")
    tail = ("\nend\n" if mod=="Ring/Crossing" else "\n") + "".join("end "+scope+"\n" for scope in reversed(stack))
    return (head+tail,head[:bound]+head[bound:].replace(old,new)+tail,head.count("\n",0,start)+1,len(head.splitlines()))


def trial(cmd,src,env,n,case):
    label, mod, theorem, old, new = case
    head, mutant, start, end = prefix(src,case)
    name = f"RingControl{n}"
    original = compile_trial(cmd,src,env,name,head)
    if original.returncode or original.stdout.strip():
        raise RuntimeError(f"Clean prefix failed {label}\n"+original.stdout[:900])
    p = compile_trial(cmd,src,env,name,mutant)
    errors = re.findall("^"+name+r"\.lean:(\d+):(\d+): error: (.*)$",p.stdout,re.M)
    invalid = r"unknown (identifier|package|module|constant)|unexpected (end|token)|heartbeat|timed out|"
    invalid += r"recursion depth|object file|import failed|invalid 'end'|unterminated|parser error|PANIC"
    kernel = r"type mismatch|failed|unsolved goals|unexpected type|could not|no goals to be solved|not definitionally equal"
    if (p.returncode!=1 or not errors or re.search(invalid,p.stdout,re.I)
            or not start <= int(errors[0][0]) <= end or not re.search(kernel,errors[0][2])):
        raise RuntimeError(f"Wrong result {label} expected {start}–{end}\n"+p.stdout[:1200])
    line, col, kind = errors[0]
    return f"REJECT {mod}.{theorem} / {label}\n  Clean prefix PASS. {mod}.lean:{line}:{col} {kind}"



def leaks(cmd,src,env):
    base=(src/"verify/RingAudit.lean").read_text().split("set_option maxHeartbeats",1)[0]
    base+="""
open NumberField RimEuler.Cells RingPaper
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ}
    {W : Diagram n (level K)} {X : Divisor n (level K)}
structure Circular (W : Diagram n (level K)) (X : Divisor n (level K)) (F : Models.Continuation U) : Prop where
  legitimate : ForestLaw W F.spectrum
  hidden : Manuscript W X F (lambda W)
def disguise (h : Circular W X F) : ForestLaw W F.spectrum := h.legitimate
def sharpCopy := @RingPaper.formula13
def accidentalFrame := @RingPaper.SubsetInertia
noncomputable def hiddenPolar := @RingPaper.polar
def recycled := @RingPaper.Phase.necessary
def extra (_ : True) : True := trivial
"""
    end="\nend RingAudit\n"
    good=compile_trial(cmd,src,env,"RingClean",base+end)
    if good.returncode or good.stdout.strip():
        raise RuntimeError("Invalid controls "+good.stdout[:600])
    cases=[
        ("answer hidden in a structure","inspectOne ``disguise true [] [``Manuscript] true",
         "PREMISES RingAudit.disguise: forbidden dependency RingPaper.Manuscript"),
        ("sharp bound smuggled into the proof","inspectOne ``sharpCopy false [] [``formula13]",
         "BODY RingAudit.sharpCopy: forbidden dependency RingPaper.formula13"),
        ("subset inertia hidden in main theorem","inspectOne ``accidentalFrame false [] [``SubsetInertia]",
         "BODY RingAudit.accidentalFrame: forbidden dependency RingPaper.SubsetInertia"),
        ("polarization as premise","inspectOne ``hiddenPolar false [] [``polar]",
         "BODY RingAudit.hiddenPolar: forbidden dependency RingPaper.polar"),
        ("sharp inequality via converse","inspectOne ``recycled false [] [``Phase.necessary]",
         "BODY RingAudit.recycled: forbidden dependency RingPaper.Phase.necessary"),
        ("unexpected premise","spine ``extra []","RingAudit.extra: binder heads changed")]
    lines=[]
    for i,(key,expr,msg) in enumerate(cases):
        p=compile_trial(cmd,src,env,"RingLeak"+str(i),base+"\nset_option maxHeartbeats 0 in\nrun_cmd do "+expr+end)
        if p.returncode!=1 or msg not in p.stdout or p.stdout.count("error:")!=1:
            raise RuntimeError("Unexpected control result "+key+"\n"+p.stdout[:900])
        lines.append("REJECT Audit / "+key+"\n  Clean PASS. "+msg)
    return lines


def check(cmd,src,env,log,jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        runs = [pool.submit(trial,cmd,src,env,i,case) for i,case in enumerate(CASES)]
        results = [p.result() for p in runs]
    results += leaks(cmd,src,env)
    (log/"ring-mutations.log").write_text("\n".join(results)+"\n")
    print(f"PASS {len(results)} ring controls rejected",flush=True)
