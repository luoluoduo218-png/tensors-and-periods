import ATG.Atlas
import ATG.Smooth
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Signed local coordinates for the actual functions. The gap 1 follows
from t ≥ 1 on the guard and y ≤ -1 on the closing seam. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Filter
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}

def axis (A : Seam S G) (a : S) (g : G) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (A.val a t g))

theorem axis_le {a : S} {g : G} {l r h : ℝ}
    (w : ∀ x, 0 < A.val a x g → x ∈ Set.Icc l r ∧ A.val a x g ≤ h) :
    axis A a g Set.univ ≤ ENNReal.ofReal h * ENNReal.ofReal (r-l) := by
  rw [axis,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have aux : (fun t => ENNReal.ofReal (A.val a t g)) ≤
      (Set.Icc l r).indicator (fun _ => ENNReal.ofReal h) := by
    intro x
    by_cases hx : 0 < A.val a x g
    · rw [Set.indicator_of_mem (w _ hx).1]
      exact ENNReal.ofReal_le_ofReal (w _ hx).2
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
  exact (lintegral_mono aux).trans (by
    rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc])

theorem axis_finite (F : Functions A) {a : S} (ca : A.cut a) {l r : ℝ}
    (win : window A a l r) (g : G) : IsFiniteMeasure (axis A a g) := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := l) (b := r)).image (F.smooth a ca g).continuous).bddAbove
  have e := axis_le (A := A) (a := a) (l := l) (r := r) (g := g) (h := |B|) fun x hx =>
    ⟨win x g hx, (hB ⟨x,win x g hx,rfl⟩).trans (le_abs_self _)⟩
  exact ⟨lt_of_le_of_lt e (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

theorem axis_active (F : Functions A) {a : S} (ca : A.cut a) (g : G) :
    ∀ᵐ t ∂axis A a g, 0 < A.val a t g := by
  apply (ae_withDensity_iff (F.smooth _ ca g).continuous.measurable.ennreal_ofReal).mpr
  exact Eventually.of_forall fun _ h => by simpa using (pos_iff_ne_zero.mpr h)

def coord (x : ℝ) := Real.exp (-x)

theorem coord_cont : Continuous coord := continuous_id.neg.rexp

theorem coord_small {x : ℝ} (hx : 1 ≤ x) : |coord x| ≤ 1 := by
  rw [coord,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith)

theorem coord_big {y : ℝ} (hy : y ≤ -1) : 2 ≤ |coord y| := by
  rw [coord,abs_of_pos (exp_pos _)]
  linarith [Real.add_one_le_exp (-y)]

theorem apart {u x : ℝ} (hu : 2 ≤ |u|) (hx : 1 ≤ x) : 1 ≤ |u-coord x| := by
  linarith [abs_sub_abs_le_abs_sub u (coord x),coord_small hx]

theorem coord_close {x y ρ : ℝ} (hx : 1 ≤ x) (hρ : ρ ≤ 1) (d : |x-y| ≤ ρ) :
    |coord x - coord y| ≤ 2*ρ := by
  have e : coord x - coord y = coord x * (1 - Real.exp (x-y)) := by
    unfold coord
    rw [mul_sub,mul_one,← Real.exp_add,show -x+(x-y) = -y by ring]
  rw [e,abs_mul,abs_sub_comm 1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coord_small hx)).trans
    ((Real.abs_exp_sub_one_le (d.trans hρ)).trans (by linarith))

variable {a c : S} {M ρ : ℝ}

def archMeasure (A : Seam S G) (c : S) (σ g : G) :=
  (axis A c g).map coord + (axis A c (g*σ)).map (fun t => -coord t)

theorem arch_finite (F : Functions A) (cc : A.cut c) (w : window A c (-M) (-1))
    (σ g : G) : IsFiniteMeasure (archMeasure A c σ g) := by
  letI := axis_finite F cc w g
  letI := axis_finite F cc w (g*σ)
  unfold archMeasure
  infer_instance

theorem arch_far (F : Functions A) (cc : A.cut c) (w : window A c (-M) (-1))
    (σ g : G) : ∀ᵐ u ∂archMeasure A c σ g, 2 ≤ |u| := by
  have meas : MeasurableSet {u : ℝ | 2 ≤ |u|} :=
    (isClosed_le continuous_const continuous_id.abs).measurableSet
  apply ae_add_measure_iff.mpr
  constructor
  · apply (ae_map_iff coord_cont.measurable.aemeasurable meas).mpr
    filter_upwards [axis_active F cc g] with x hx
    exact coord_big (w _ _ hx).2
  · apply (ae_map_iff coord_cont.neg.measurable.aemeasurable meas).mpr
    filter_upwards [axis_active F cc (g*σ)] with x hx
    simpa using coord_big (w _ _ hx).2

def archValue (A : Seam S G) (c : S) (σ : G) (t : ℝ) (g : G) :=
  (∫ u, kernel (coord t) u ∂archMeasure A c σ g) / 2

theorem arch_cont (F : Functions A) (cc : A.cut c) (w : window A c (-M) (-1))
    (σ g : G) : ContinuousOn (fun t => archValue A c σ t g) (Set.Icc 1 M) := by
  letI := arch_finite F cc w σ g
  have far := arch_far F cc w σ g
  have b (x) (hx : x ∈ Set.Icc 1 M) :
      ∀ᵐ u ∂archMeasure A c σ g, 1 ≤ |u - coord x| :=
    far.mono (fun _ hu => apart hu hx.1)
  apply ContinuousOn.div_const
  refine continuousOn_of_dominated (F := fun t u => kernel (coord t) u) ?_ ?_
    (integrable_const (1:ℝ)) ?_
  · exact fun x hx => (legal_of_separation zero_lt_one (b x hx)).2.aestronglyMeasurable
  · intro x hx
    filter_upwards [b x hx] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernel (coord x) u by unfold kernel; positivity)]
    simpa [kernel] using (div_le_div_of_nonneg_left zero_le_one zero_lt_one hu)
  · filter_upwards [far] with u hu
    refine continuousOn_const.div ((continuous_const.sub coord_cont).abs.continuousOn) ?_
    intro x hx
    exact (zero_lt_one.trans_le (apart hu hx.1)).ne'

theorem light (F : Functions A) (ha : thin A M ρ a) {x : ℝ} {g : G} (hx : 0 < A.val a x g)
    (hρ : ρ ≤ 1) :
    IsFiniteMeasure ((axis A a g).map coord) ∧
    ((axis A a g).map coord).real Set.univ ≤ ρ^2 ∧
    ∀ᵐ u ∂(axis A a g).map coord, |coord x-u| ≤ 2*ρ := by
  obtain ⟨l,r,j,hl,_,hd,ca,lr,h⟩ := ha
  have win : window A a l r := fun _ _ hy => ⟨(h _ _ hy).1,(h _ _ hy).2.1⟩
  letI := axis_finite F ca win g
  have e := axis_le (A := A) (a := a) (l := l) (r := r) (g := g) (h := ρ) fun y hy =>
    ⟨win y g hy,(h _ _ hy).2.2.2⟩
  obtain ⟨x₁,x₂⟩ := win _ _ hx
  have nn : 0 ≤ ρ := by linarith
  refine ⟨inferInstance,?_,?_⟩
  · rw [measureReal_def,Measure.map_apply coord_cont.measurable MeasurableSet.univ,
      Set.preimage_univ]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) e).trans
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal nn,ENNReal.toReal_ofReal (sub_nonneg.mpr lr),sq]
    exact mul_le_mul_of_nonneg_left hd nn
  · have m : MeasurableSet {u | |coord x-u| ≤ 2*ρ} :=
      (isClosed_le (continuous_const.sub continuous_id).abs continuous_const).measurableSet
    apply (ae_map_iff coord_cont.measurable.aemeasurable m).mpr
    filter_upwards [axis_active F ca g] with y hy
    obtain ⟨y₁,y₂⟩ := win _ _ hy
    exact coord_close (hl.trans x₁) hρ (by rw [abs_sub_le_iff]; constructor <;> linarith)

end ATG.Cycle.Fine
