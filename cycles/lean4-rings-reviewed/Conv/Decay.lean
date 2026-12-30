import Conv.Line

/-! Choose one exponent strictly between 1/2 and both original rates.
The residual exponent on the first factor is positive at every order. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real Finset
open ATG.Cycle.Fine.Analytic
open scoped ContDiff

namespace RingPaper

theorem weighted_bound {a b c U V : ℝ} (hc : 0 ≤ c) (cb : c ≤ b)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (x y r s : ℝ)
    (ur : |r| ≤ U * exp (-a*|y|)) (vs : |s| ≤ V * exp (-b*|x-y|)) :
    ‖r*s‖ ≤ (U*V * exp (-(a-c)*|y|)) * exp (-c*|x|) := by
  have m : |x| ≤ |y| + |x-y| := by
    simpa only [sub_zero,add_comm] using abs_sub_le x y 0
  have q : -a*|y| + -b*|x-y| ≤ -(a-c)*|y| + -c*|x| := by
    linarith [mul_le_mul_of_nonneg_left m hc,
      mul_le_mul_of_nonneg_right cb (abs_nonneg (x-y))]
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul ur vs (abs_nonneg _) (mul_nonneg hu (exp_pos _).le)).trans
  have z := mul_le_mul_of_nonneg_left (exp_le_exp.mpr q) (mul_nonneg hu hv)
  rw [exp_add,exp_add] at z
  convert z using 1 <;> ring

theorem rapid_line (f g : Line) : Rapid (lineConv f.val g.val) := by
  obtain ⟨_,a,pa,hf⟩ := (show Rapid f.val from f.property)
  obtain ⟨_,b,pb,hg⟩ := (show Rapid g.val from g.property)
  obtain ⟨c,hc,t⟩ := exists_between (lt_min pa pb)
  obtain ⟨ca,cb⟩ := lt_min_iff.mp t
  obtain ⟨U,hu,u⟩ := hf 0
  rw [iteratedDeriv_zero] at u
  refine ⟨smooth_line f g,c,hc,?_⟩
  intro n
  obtain ⟨V,hv,v⟩ := hg n
  let H (y : ℝ) := U*V * exp (-(a-c)*|y|)
  have ih : Integrable H := (expTail (sub_pos.mpr ca)).const_mul _
  have ph (y : ℝ) : 0 ≤ H y := mul_nonneg (mul_nonneg hu hv) (exp_pos _).le
  refine ⟨∫ y, H y, integral_nonneg ph,?_⟩
  intro x
  rw [derivative_convolution,lineConv_apply,← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (ih.mul_const _)
  exact Eventually.of_forall fun y =>
    weighted_bound (by linarith : 0 ≤ c) cb.le hu hv x y _ _ (u y) (v (x-y))

def line (f g : Line) : Line := ⟨lineConv f.val g.val,rapid_line f g⟩

variable {G : Type} [Group G] [Fintype G] (a b : Signed G)

/-- Group convolution without sign or support restrictions. -/
def conv : Signed G := fun g =>
  (Fintype.card G:ℝ)⁻¹ • ∑ j, line (a j) (b (j⁻¹*g))

theorem conv_apply (g : G) : (conv a b g).val = product a b g := by
  unfold conv
  rw [Submodule.coe_smul, Submodule.coe_sum]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, sum_apply]
  rfl

theorem rapid_conv (g : G) : Rapid (product a b g) :=
  (conv_apply a b g) ▸ (show Rapid (conv a b g).val from (conv a b g).property)

theorem conv_cut (ha : Cut a) (hb : Cut b) : conv a b = convolve a b := by
  funext g
  exact Subtype.ext ((conv_apply a b g).trans (conv_eq ha hb g).symm)

end RingPaper
