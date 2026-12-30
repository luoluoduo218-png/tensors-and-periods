import ATG.ArtinCycle
import Lean.Util.CollectAxioms

/-!
在给定第一卷两条分离边的极化显式公式时，核查环公式真正需要哪些输入。
本文件是外部检查，不修改原工程。OpenAI 原文按 0364b3e 的 TeX 行号定位。
-/
set_option autoImplicit false
noncomputable section
open NumberField Finset MeasureTheory
namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

/-- 第一卷 8510–8525 行用于分离的紧支非负剖面。
    极化等式写在整个实轴和有限群上，不含闭环的欧拉数。 -/
def separatedFormula (F : Models.Continuation U) : Prop :=
  ∀ (a c : Signed (Gal K)) (M : ℝ), Cut a → Cut c →
    window (seam (Gal K)) a 1 M → window (seam (Gal K)) c (-M) (-1) →
    (∫ y, ((level K).places M).potential (seam (Gal K)) c y ∂ambient (seam (Gal K)) a) =
      (seam (Gal K)).μ a * (seam (Gal K)).ν c + (seam (Gal K)).ν a * (seam (Gal K)).μ c -
        (quadratic F.spectrum (a+c) - quadratic F.spectrum a - quadratic F.spectrum c)

/-- 从整个空间的积分换到切口的非零区域。 -/
theorem restricted_pair (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (c : Signed (Gal K)) (M : ℝ) (hc : Cut c) (wc : window (seam (Gal K)) c (-M) (-1)) :
    TwoSeams (Z.space k).P (Z.space k).family
      (((level K).places M).atlas (seam (Gal K)) (functions_spec (Gal K)) c M hc wc) := by
  intro a ha wa
  exact ((embedded (functions_spec (Gal K)) ha).integral_map
    (((level K).places M).potential (seam (Gal K)) c)).symm.trans (eq a c M ha hc wa wc)

/-- 在已给定延拓、零点计数和分离剖面公式时，调用原细分定理。 -/
theorem cycle_of_separated (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (R : Complexes n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (E : Deletion R (Z.space k) s)
    (rules : CohomologyLaws E T (arch_total (K:=K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    R.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) := by
  let h := arch_total (K:=K)
  let data : Inputs (seam (Gal K)) (E.arithmetic T h) (Z.space k).family 0 := {
    functions := functions_spec (Gal K)
    haar := haar (Gal K)
    packetIntegral := (Z.space k).packets
    mass := mass_spec (Gal K)
    level := level K
    explicit := restricted_pair eq Z k
    frames := fun c m a w =>
      (E.geometry T h m (rules.reserve m)).frames
        (T:= ((level K).places m).atlas (seam (Gal K)) (functions_spec (Gal K)) c m a w)
        (functions_spec (Gal K)) ((level K).unit m) ((level K).normalized h m)
        (rules.maps c m a w) 0
  }
  rw [E.widths M X hc]
  apply Fine.formula (seam (Gal K)) (E.arithmetic T h) (Z.space k).family s
    data hs (fun _ _ => rfl) Supported _ (Z.space k).truncate
  intro i a
  obtain ⟨y,u,e,_⟩ := T.supported i a
  exact ⟨y,u,e⟩

/-- 三角形的辅助弦由空类型编号，故这个条件自动成立。 -/
theorem triangle_chord {S I : Type} [Zero S] (X : Twist 0 S I) : X.chord = 0 := by
  funext j
  exact Fin.elim0 j

/-- 核查四边形的范围。如果给定非零且谱包为零的厚度，
    用它作辅助弦时，不能从零谱包推得定理要求的函数等式。
    这里不假定每一个谱模型都存在这种厚度。 -/
theorem four_chord {G Ω : Type} [Group G] [Fintype G]
    (D : Spectrum G Ω) (u : Signed G) (h : u ≠ 0) (hz : D.fourier u = 0) :
    ∃ c : Fin 1 → Signed G, (∀ i, D.fourier (c i) = 0) ∧ c ≠ 0 := by
  refine ⟨fun _ => u, fun _ => hz, ?_⟩
  exact fun e => h (congrFun e 0)

/-- 三角形仍需同一组几何与谱输入。这里没有弦的附加条件。 -/
theorem triangle_of_separated (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (R : Complexes 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (E : Deletion R (Z.space k) s)
    (rules : CohomologyLaws E T (arch_total (K:=K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    R.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_separated eq Z k T R hs E rules M X (triangle_chord X)

#check @artin_cycle
#check @cycle_of_separated
#check @triangle_of_separated
#print axioms artin_cycle
#print axioms triangle_of_separated
#print axioms cycle_of_separated
#print axioms triangle_chord
#print axioms four_chord
end ATG.Cycle.Fine.Fields

/- 只检查下列名字的传递依赖。使用原定理作对照，核对新定理需要和不需要哪些输入。 -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := [
    ``ATG.Cycle.fromCuts, ``ATG.Cycle.Fine.fine, ``ATG.Cycle.Fine.formula,
    ``ATG.Cycle.Fine.Analytic.Padding, ``ATG.Cycle.Fine.Complexes,
    ``ATG.Cycle.Fine.Analytic.Deletion, ``ATG.Cycle.Fine.Analytic.CohomologyLaws,
    ``ATG.Cycle.Fine.Fields.Models.Continuation, ``ATG.Cycle.Fine.Fields.ZeroCount]
  let longPath := [``ATG.Cycle.Fine.Analytic.WeilLimit, ``ATG.Cycle.Fine.Fields.Models.Analysis,
                   ``ATG.Cycle.Fine.Fields.Models.Analysis.limit]
  let shortPath := [``ATG.Cycle.Fine.Fields.separatedFormula,
                    ``ATG.Cycle.Fine.Fields.restricted_pair]
  for (target, earlier) in [(``ATG.Cycle.Fine.Fields.artin_cycle, true),
                            (``ATG.Cycle.Fine.Fields.cycle_of_separated, false),
                            (``ATG.Cycle.Fine.Fields.triangle_of_separated, false)] do
    let (_, res) := ((CollectAxioms.collect target).run env).run {}
    for a in res.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a}"
    let need := names ++ (if earlier then longPath else shortPath)
    let omitNames := if earlier then shortPath else longPath ++ [``ATG.Cycle.Fine.Fields.artin_cycle]
    for a in need do
      unless res.visited.contains a do throwError "{target} missing dependency {a}"
    for a in omitNames do
      if res.visited.contains a then throwError "{target} depends on {a}"
    logInfo m!"PASS {target}\nRequired {need}\nAbsent {omitNames}"

