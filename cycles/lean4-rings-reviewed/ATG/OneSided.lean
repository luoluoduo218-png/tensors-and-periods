import ATG.Ambient

/-! One-sided kernels. A displacement m log q is counted once, from
the later to the earlier time. For the two opposite bands only this
orientation contributes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
    {a c : S} {M x ε : ℝ}

def past (x ε : ℝ) := {u : ℝ | exp (ε-x) ≤ |u|}

theorem past_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) (he : 0 < ε) :
    Integrable (kernel (coord x)) (μ.restrict (past x ε)) := by
  have p : 0 < exp (ε-x) - coord x := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have meas : MeasurableSet (past x ε) :=
    (isClosed_le continuous_const continuous_id.abs).measurableSet
  apply (legal_of_separation p _).2
  filter_upwards [ae_restrict_mem (μ := μ) meas] with u hu
  have h : exp (ε-x) ≤ |u| := hu
  have b := abs_sub_abs_le_abs_sub u (coord x)
  rw [abs_of_pos (show 0 < coord x from exp_pos _)] at b
  exact (sub_le_sub h le_rfl).trans b

theorem past_far (F : Functions A) (cc : A.cut c) (wc : window A c (-M) (-1))
    (σ g : G) (hx : 1 ≤ x) (e : ε ≤ 1) :
    (archMeasure A c σ g).restrict (past x ε) = archMeasure A c σ g := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [arch_far F cc wc σ g] with u hu
  exact (exp_le_one_iff.mpr (show ε-x ≤ 0 by linarith)).trans (by linarith : 1 ≤ |u|)

theorem near_zero (F : Functions A) (ca : A.cut a) (wa : window A a 1 M)
    (σ g : G) (hx : x ≤ -1) (e : 0 < ε) :
    (archMeasure A a σ g).restrict (past x ε) = 0 := by
  have m : MeasurableSet (past x ε) :=
    (isClosed_le continuous_const continuous_id.abs).measurableSet
  have u : 1 < exp (ε-x) := one_lt_exp_iff.mpr (by linarith)
  have h (j : G) : ∀ᵐ t ∂axis A a j, |coord t| ≤ 1 :=
    (axis_active F ca j).mono fun _ ht => coord_small (wa _ _ ht).1
  rw [Measure.restrict_eq_zero,archMeasure,Measure.add_apply,
    Measure.map_apply coord_cont.measurable m,Measure.map_apply coord_cont.neg.measurable m]
  apply add_eq_zero.mpr
  constructor
  · apply measure_mono_null _ (ae_iff.mp (h g))
    intro t ht
    exact not_le.mpr (u.trans_le ht)
  · apply measure_mono_null _ (ae_iff.mp (h (g*σ)))
    intro t ht
    change exp (ε-x) ≤ |-coord t| at ht
    rw [abs_neg] at ht
    exact not_le.mpr (u.trans_le ht)

namespace Chart

def pastValue (v : Chart G) (A : Seam S G) (c : S) (ε x : ℝ) (g : G) :=
  match v with
  | .infinity σ =>
    (∫ u, kernel (coord x) u ∂(archMeasure A c σ g).restrict (past x ε)) / 2
  | .prime O =>
    ∑ j, if O.shift j < 0 then O.wt A c x g j * O.coeffAt x j else 0

theorem arch_bounded (F : Functions A) {b : S} (cb : A.cut b)
    {l r : ℝ} (w : window A b l r) (σ g : G) :
    IsFiniteMeasure (archMeasure A b σ g) := by
  letI := axis_finite F cb w g
  letI := axis_finite F cb w (g*σ)
  unfold archMeasure
  infer_instance

theorem past_add [Fintype G] (F : Functions A) (mass : Mass A) (ca : A.cut a) (cc : A.cut c)
    (v : Chart G) (he : 0 < ε) (x : ℝ) (g : G) :
    v.pastValue A (a+c) ε x g = v.pastValue A a ε x g + v.pastValue A c ε x g := by
  cases v with
  | infinity σ =>
    obtain ⟨_,_,wa⟩ := mass.compact a ca
    obtain ⟨_,_,wc⟩ := mass.compact c cc
    haveI := arch_bounded F ca wa σ g
    haveI := arch_bounded F cc wc σ g
    simp only [pastValue,arch_add F ca cc,Measure.restrict_add,
      integral_add_measure (past_integrable _ x he) (past_integrable _ x he),add_div]
  | prime O =>
    simp only [pastValue,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp [OrbitData.wt,F.add,add_mul]

theorem past_full (F : Functions A) (cc : A.cut c) (wc : window A c (-M) (-1))
    (v : Chart G) (g : G) (hx : 1 ≤ x) (e : ε ≤ 1) :
    v.pastValue A c ε x g = v.value A c x g := by
  cases v with
  | infinity σ => simp [pastValue,value,archValue,past_far F cc wc _ _ hx e]
  | prime O =>
    apply sum_congr rfl
    intro j _
    split
    · rfl
    · rename_i h
      have z : O.wt A c x g j = 0 := by
        apply le_antisymm _ (F.nn _ cc _ _)
        by_contra! pos
        have hi := (wc _ _ pos).2
        linarith
      rw [z,zero_mul]

theorem past_empty (F : Functions A) (ca : A.cut a) (wa : window A a 1 M)
    (v : Chart G) (g : G) (hx : x ≤ -1) (e : 0 < ε) :
    v.pastValue A a ε x g = 0 := by
  cases v with
  | infinity σ => simp [pastValue,near_zero F ca wa _ _ hx e]
  | prime O =>
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      have z : O.wt A a x g j = 0 := by
        apply le_antisymm _ (F.nn _ ca _ _)
        by_contra! pos
        have lo := (wa _ _ pos).1
        linarith
      rw [z,zero_mul]
    · rfl
end Chart
end ATG.Cycle.Fine
