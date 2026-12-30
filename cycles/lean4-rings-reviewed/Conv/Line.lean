import ATG.Product
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Smoothness of noncompact one-dimensional convolutions.
The second balanced factor supplies uniform bounds at every order,
while the first is an integrable majorant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real
open ATG.Cycle.Fine.Analytic
open scoped ContDiff

namespace RingPaper

theorem balance_eq_twisted (u : ℝ → ℝ) : balance u = twisted (1/2) u := by
  ext x
  simp only [balance,twisted,one_div,inv_mul_eq_div]

theorem balanced_int (f : Line) : Integrable (balance f.val) := by
  rw [balance_eq_twisted]
  exact Line.integral f (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)

theorem balanced_differentiable (g : Line) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n (balance g.val)) :=
  (balanced (show Rapid g.val from g.property).1).differentiable_iteratedDeriv n
    (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _))

theorem balanced_bound (g : Line) (n : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedDeriv n (balance g.val) x‖ ≤ B := by
  obtain ⟨_,a,ha,h⟩ := (show Rapid g.val from g.property)
  obtain ⟨B,b,t⟩ := h n
  refine ⟨B, fun x => ?_⟩
  rw [Real.norm_eq_abs]
  have u : exp (-a*|x|) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  exact (t x).trans (mul_le_of_le_one_right b u)

theorem integrable_step (f g : Line) (n : ℕ) (x : ℝ) :
    Integrable (fun y => balance f.val y * iteratedDeriv n (balance g.val) (x-y)) := by
  obtain ⟨B,hB⟩ := balanced_bound g n
  have c := (balanced (show Rapid f.val from f.property).1).continuous
  have d := (balanced_differentiable g n).continuous
  apply ((balanced_int f).norm.mul_const B).mono'
    (c.mul (d.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem derivative_step (f g : Line) (n : ℕ) (x : ℝ) :
    HasDerivAt (lineConv (balance f.val) (iteratedDeriv n (balance g.val)))
      (lineConv (balance f.val) (iteratedDeriv (n+1) (balance g.val)) x) x := by
  let F (m : ℕ) (t y : ℝ) := balance f.val y * iteratedDeriv m (balance g.val) (t-y)
  obtain ⟨B,hB⟩ := balanced_bound g (n+1)
  have hbound : ∀ᵐ y : ℝ, ∀ t ∈ Metric.ball x 1, ‖F (n+1) t y‖ ≤ ‖balance f.val y‖ * B :=
    Eventually.of_forall fun y t _ => by
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hd : ∀ᵐ y : ℝ, ∀ t ∈ Metric.ball x 1,
      HasDerivAt (fun t => F n t y) (F (n+1) t y) t := by
    refine Eventually.of_forall fun y t _ => ?_
    have u := (balanced_differentiable g n (t-y)).hasDerivAt
    have v := (u.comp t ((hasDerivAt_id t).sub_const y)).const_mul (balance f.val y)
    simpa only [F, iteratedDeriv_succ, Function.comp_def, id, mul_one] using v
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F n) (F':=F (n+1))
    zero_lt_one (Eventually.of_forall fun t => (integrable_step f g n t).aestronglyMeasurable)
    (integrable_step f g n x) (integrable_step f g (n+1) x).aestronglyMeasurable
    hbound ((balanced_int f).norm.mul_const B) hd).2

theorem balanced_convolution (f g : Line) : balance (lineConv f.val g.val) =
    lineConv (balance f.val) (balance g.val) := by
  simp only [balance_eq_twisted]
  exact funext (line_twist _ _ _)

theorem derivative_convolution (f g : Line) (n : ℕ) :
    iteratedDeriv n (balance (lineConv f.val g.val)) =
      lineConv (balance f.val) (iteratedDeriv n (balance g.val)) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero,balanced_convolution]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (derivative_step f g n x).deriv

theorem smooth_line (f g : Line) : ContDiff ℝ ∞ (lineConv f.val g.val) := by
  have h : ContDiff ℝ ∞ (balance (lineConv f.val g.val)) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro n _
    rw [derivative_convolution]
    exact fun x => (derivative_step f g n x).differentiableAt
  have r : lineConv f.val g.val =
      fun x => exp (-(x/2)) * balance (lineConv f.val g.val) x := by
    ext x
    rw [balance, ← mul_assoc, ← exp_add,neg_add_cancel,exp_zero,one_mul]
  rw [r]
  exact (contDiff_id.div_const (2:ℝ)).neg.exp.mul h

end RingPaper
