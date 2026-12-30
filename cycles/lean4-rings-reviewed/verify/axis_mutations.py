"""The pristine Lean prefix must compile. A mutant has to fail in the named theorem.
The second group passes the compiler and must be caught by the premise audit.
"""
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess

CASES = [
    ["wrong lower boundary sign","Alternating","telescope"," + k 0 - (-1:ℝ)^d"," - k 0 - (-1:ℝ)^d"],
    ["missing upper kernel","Alternating","telescope"," + k 0 - (-1:ℝ)^d * k d"," + k 0"],
    ["opposite next kernel","Long","component","loss l f a b j + loss l f a b (j+1)","loss l f a b j - loss l f a b (j+1)"],
    ["wrong signed Euler term","AllDegrees","complete_sum","(-1:ℝ)^j * l.val","(1:ℝ)^j * l.val"],
    ["reversed cone subtraction","Slot","pin_difference","R.euler (L.atBand M X) - R.euler (L.atBand M (P.lower X))","R.euler (L.atBand M (P.lower X)) - R.euler (L.atBand M X)"],
    ["full rim allowed as forest","Forest","forest_iff","∃ e, e ∉ E","∃ e, e ∈ E"],
    ["induced chosen by one endpoint","Forest","induced_erase","fun e => ends e ⊆ A","fun e => ({e} : Finset (Edge n)) ⊆ A"],
    ["cycle closing orientation inverted","Sides","rim_order","then (after n e,e) else","then (e,after n e) else"],
    ["erase the wrong vertex","Difference","poly_change","(w' i - w i) * polynomial w a (A.erase i) E","(w' i - w i) * polynomial w a A E"],
    ["positive energy sign","Match","term_eq","(∏ e ∈ M, -a e)","(∏ e ∈ M, a e)"],
    ["wrong Fourier matrix inverse","Measure","original_integral","(D.rep z p.2)⁻¹ i j","(D.rep z p.2) i j"],
    ["lost half in energy","Measure","cost_eq","(1:ℝ)/2 * ∑'","(1:ℝ) * ∑'"],
    ["swap exit mass","Measure","arm_charge","after n e = i then dst (seam G)","after n e = i then src (seam G)"],
    ["wrong pole displacement","Widths","width_lower","width X j - if j = P.axis","width X j + if j = P.axis"],
    ["uncorrected normalized pole","Widths","realizes","unary i v := (w i - incident x y i) *","unary i v := (w i + incident x y i) *"],
    ["discard a null chord toll","Offset","back","X.unary i v + chordCharge X.chord i * L.unit M v","X.unary i v"],
    ["discard exterior toll","Margins","back","X.unary i v + fee b i * L.unit M v","X.unary i v"],
    ["diagonal gap starts too late","Counts","square_pair","e.val = (1,3)","e.val = (1,2)"],
    ["under-count all omitted pairs","Counts","count_extra","n*(n+1)/2","n*(n-1)/2"],
    ["drop global extra masses","Global","global_at","X.val.chord i) + fee b i","X.val.chord i) - fee b i"],
    ["wrong top minus bottom","Star","cut_polynomial","value D X univ - value D (P.lower X) univ","value D X univ + value D (P.lower X) univ"],
    ["forget the inactive unary data","Star","kept","if i = P.axis then X.unary i else","if i = P.axis then 0 else"],
    ["misprice the comparison star","Price","star_difference","= scale R * P.mass := by","= scale R * (P.mass + 1) := by"],
    ["neglect incident seams","Spokes","keep_all","if i ∈ key e then parts X b e else 0","if i ∉ key e then parts X b e else 0"],
    ["wrong active unit width","Spokes","star_unit","(fun j => 1 - fee","(fun j => 2 - fee"],
    ["wrong cut slope","SingleCut","actual_cone","normalization S * p.mass * matching D X b","normalization S * (-p.mass) * matching D X b"],
    ["signed split is addition","Delta","split_mass","(fun v => max (P v) 0) - mass","(fun v => max (P v) 0) + mass"],
    ["failed translation of signed decrement","Residual","signed","(fun v => max (-(P v)) 0)","(fun v => max (P v) 0)"],
    ["retaining deleted vertex","Primary","original_unary","matching D X b (univ.erase i)","matching D X b univ"],
    ["loss of uniformity in small edge","Small","uniform_small","((hm l).trans","((hm i).trans"],
    ["incorrect final trace sign","Ring","all_cycle","univ - traceSum","univ + traceSum"],
    ["incorrect nonzero endpoint cost","SquareTrial","diag_fees","then (seam Two).ν (copy quiet)","then (seam Two).μ (copy quiet)"],
    ["zero-map obstruction ignored","Ends","endpoints","error 1 0 = 1","error 1 0 = 0"],
    ["time interval counted without probability","CellMass","mass_time","(b-a)/(Fintype.card G:ℝ)","(b-a)"],
    ["wrong place weight","CellMass","mass_place","mass (atom (.place v)) = placeWeight L v","mass (atom (.place v)) = 2 * placeWeight L v"],
    ["reversed sign of anchor","CellMass","mass_sub","mass (P-Q) = mass P - mass Q","mass (P-Q) = mass Q - mass P"],
    ["mass multiplied by group degree","CellField","mass_interval","(b-a)/Module.finrank ℚ K","(b-a)*Module.finrank ℚ K"],
    ["left closed endpoint lost","CellTrial","signs","overlap.val (.inr (0,1)) = 1","overlap.val (.inr (0,1)) = 0"],
    ["wrong right endpoint convention","CellTrial","signs","overlap.val (.inr (4,1)) = 0","overlap.val (.inr (4,1)) = -1"],
    ["too large overlapping pole","CellTrial","cost_overlap","mass overlap = -(1/2)","mass overlap = 1/2"],
    ["dropped time contribution","CellTables","simultaneous","Paper.mass L m (entries (B i) m) + mass (anchor (B i))","Paper.mass L m (entries (B i) m)"],
    ["lost width of pole","CellGraph","widths_table","mass (X.pole i) + fees X.profile i","2 * mass (X.pole i) + fees X.profile i"],
    ["foreign width added during compression","CellGraph","widths_keep","widthsOf (pinOnly X) = widthsOf X","widthsOf (pinOnly X) = fun j => widthsOf X j + 1"],
    ["wrong sign of mixed cone","CellSlot","slot_sum","(chi W (increase X i P) - chi W X)","(chi W X - chi W (increase X i P))"],
    ["wrong signed mixed slope","CellSigned","signed_delta","lambda W * mass P * poly X D (univ.erase i)","lambda W * (-mass P) * poly X D (univ.erase i)"],
    ["deleted vertex restored in signed slope","CellSigned","signed_delta","lambda W * mass P * poly X D (univ.erase i)","lambda W * mass P * poly X D univ"],
    ["calibration still keeps all vertices","CellStar","star_unit","poly (star X i) D (univ.erase i) = 1","poly (star X i) D univ = 1"],
    ["incorrect star price","CellStar","star_difference","chi W (star X i) = lambda W * mass P","chi W (star X i) = lambda W + mass P"],
    ["negative effective order allowed","CellShift","positive","(e : Effective P)","(e : Effective (-P))"],
    ["pin increment changes all axes","CellShift","increase_eq","if j = i then P else 0","if j = i then P else P"],
    ["active slot priced as uncut","CellStar","actual_slot","(lambda W * mass P * poly X D (univ.erase i))","(lambda W * poly X D (univ.erase i))"],
    ["forest after zero packet negated","CellThird","forest_zero","(lambda W * poly X D univ)","(-lambda W * poly X D univ)"],
    ["old scalar used twice","CellThird","third","(fan X)).diagram D (lambda W)","(fan X)).diagram D (lambda W * lambda W)"],
    ["energy factor doubled","CellSpectrum","cost_sum","(1:ℝ)/2 * ATG.Spectral.hs","(1:ℝ) * ATG.Spectral.hs"],
    ["zero energies counted as edges","CellSpectrum","energy_support","↔ 0 < Paper.cost","↔ 0 ≤ Paper.cost"],
    ["positive trace in all-cell main proof","CellFinal","printed","intrinsic F.spectrum (widthsOf X) (rim X) - traceSum F.spectrum","intrinsic F.spectrum (widthsOf X) (rim X) + traceSum F.spectrum"],
    ["hidden non-unit multiplier","CellCycle","normalized_cycle","HasSum (termAt W X) (poly X F.spectrum univ - ∑' z, traceTerm X F z)","HasSum (termAt W X) (2 * poly X F.spectrum univ - ∑' z, traceTerm X F z)"],
    ["positive multiplier used for negative mass","CellTrial","negative_scale","mul_lt_mul_of_neg_left lt","mul_lt_mul_of_pos_left lt"],
]

def compile_trial(cmd,src,env,name,body):
    filename = name + ".lean"
    (src/filename).write_text(body)
    return subprocess.run([*cmd,filename],cwd=src,env=env,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def prefix(src,case):
    label, mod, theorem, old, new = case
    base = (src/"Axis"/(mod+".lean")).read_text()
    marker = "theorem "+theorem+" "
    if base.count(marker)!=1:
        raise RuntimeError("Stale theorem "+theorem)
    start = base.index(marker)
    end = base.index("\n\n",start)
    head = base[:end]
    stack = []
    for line in head.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop()!=line.split()[1]:
                raise RuntimeError("Namespace "+label)
    if head.count(old)!=1 or old==new or "\n" in old+new:
        raise RuntimeError(f"Nonunique change {label}: {head.count(old)}")
    tail = "\n" + "".join("end "+scope+"\n" for scope in reversed(stack))
    return (head+tail,head.replace(old,new)+tail,head.count("\n",0,start)+1,len(head.splitlines()))


def trial(cmd,src,env,n,case):
    label, mod, theorem, old, new = case
    head, mutant, start, end = prefix(src,case)
    name = f"AxisControl{n}"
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


def check(cmd,src,env,log,jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        runs = [pool.submit(trial,cmd,src,env,i,case) for i,case in enumerate(CASES)]
        results = [p.result() for p in runs]
    results += leaks(cmd,src,env)
    (log/"axis-mutations.log").write_text("\n".join(results)+"\n")
    print(f"PASS {len(results)} Euler controls rejected",flush=True)


def leaks(cmd,src,env):
    # Reuse exactly the production definition-closure and signature checkers.
    base = (src/"verify/AxisAudit.lean").read_text().split("set_option maxHeartbeats",1)[0]
    base += """
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ}
    {D : Spectrum G Ω} {S : AllPairs.System n L} [MeasurableSpace G]

structure Disguised (Q : AllPairs.System n L) (E : Spectrum G Ω) : Prop where
  active : ActiveForests Q E
  hidden : ∀ b y, EulerData (core Q b y).diagram E (normalization Q)

def leak (p : Disguised S D) : ActiveForests S D := p.active
def splice (Q : AllPairs.System n L) (E : Spectrum G Ω) :=
  EffectiveTheorem Q E ∧ ForestTheorem Q E
structure Embedded (W : Cells.Diagram n L) (E : Spectrum G Ω) : Prop where
  slot : Cells.SlotLaw W E
  hidden : Cells.EffectiveLaw W E
def hiddenDeletion {W : Cells.Diagram n L} (a : Embedded W D) := a.slot
def hiddenScale := @RimEuler.Cells.UnitObject
def hiddenCircular := @RimEuler.Cells.Test.reverse
def finalResult := @RimEuler.Cells.cycle_by_cone
noncomputable def diagramAsOracle := @RimEuler.Cells.Test.exampleDiagram
noncomputable def contraction := @RimEuler.Cells.traceTerm
def extra (_ : True) : True := trivial
def reverseUse := @RimEuler.AllPairs.active_of_print
def circular := @RimEuler.AllPairs.all_cycle
noncomputable def traceAlias := @ATG.Cycle.Fine.Analytic.traceSum
"""
    end = "\nend AxisAudit\n"
    ok = compile_trial(cmd,src,env,"AxisClean",base+end)
    if ok.returncode or ok.stdout.strip():
        raise RuntimeError("Control declarations not well typed\n"+ok.stdout[:1200])
    controls = [
        ("EulerData hidden in a structure", "inspectOne ``leak true [] [``EulerData] true",
         "PREMISES AxisAudit.leak: forbidden dependency Quantitative.EulerData"),
        ("smuggled forest theorem", "inspectOne ``splice false [] [``ForestTheorem]",
         "BODY AxisAudit.splice: forbidden dependency RimEuler.AllPairs.ForestTheorem"),
        ("reverse route in forward proof", "inspectOne ``reverseUse false [] [``AllPairs.active_of_print]",
         "BODY AxisAudit.reverseUse: forbidden dependency RimEuler.AllPairs.active_of_print"),
        ("recycled ring answer","inspectOne ``circular false [] [``all_cycle]",
         "BODY AxisAudit.circular: forbidden dependency RimEuler.AllPairs.all_cycle"),
        ("hidden trace","inspectOne ``traceAlias false [] [``traceSum]",
         "BODY AxisAudit.traceAlias: forbidden dependency ATG.Cycle.Fine.Analytic.traceSum"),
        ("deletion hidden inside active slot","inspectOne ``hiddenDeletion true [] [``Cells.EffectiveLaw] true",
         "PREMISES AxisAudit.hiddenDeletion: forbidden dependency RimEuler.Cells.EffectiveLaw"),
        ("assumed unit normalization","inspectOne ``hiddenScale false [] [``Cells.UnitObject]",
         "BODY AxisAudit.hiddenScale: forbidden dependency RimEuler.Cells.UnitObject"),
        ("reversed slot derivation","inspectOne ``hiddenCircular false [] [``Cells.Test.reverse]",
         "BODY AxisAudit.hiddenCircular: forbidden dependency RimEuler.Cells.Test.reverse"),
        ("full cycle result as premise","inspectOne ``finalResult false [] [``Cells.cycle_by_cone]",
         "BODY AxisAudit.finalResult: forbidden dependency RimEuler.Cells.cycle_by_cone"),
        ("test diagram in production proof","inspectOne ``diagramAsOracle false [] [``Cells.Test.exampleDiagram]",
         "BODY AxisAudit.diagramAsOracle: forbidden dependency RimEuler.Cells.Test.exampleDiagram"),
        ("trace integral hidden in a definition","inspectOne ``contraction false [] [``Cells.traceTerm]",
         "BODY AxisAudit.contraction: forbidden dependency RimEuler.Cells.traceTerm"),
        ("unexpected binder","spine ``extra []","AxisAudit.extra: binder heads changed"),
    ]
    result = []
    for i,(name,body,msg) in enumerate(controls):
        data = base + "\nset_option maxHeartbeats 0 in\nrun_cmd do " + body + end
        p = compile_trial(cmd,src,env,"AxisLeak"+str(i),data)
        if p.returncode!=1 or msg not in p.stdout or p.stdout.count("error:")!=1:
            raise RuntimeError(f"Unexpected audit result {name}\n"+p.stdout[:1000])
        result.append("REJECT Audit / "+name+"\n  Clean PASS. "+msg)
    return result
