import Pad.Interpolation

/-! Exact real integrals. In particular the strict inequality at the
output rate cannot be dropped from this majorant argument. -/
set_option autoImplicit false
noncomputable section
open Real Set MeasureTheory
namespace Quantitative

def envelope (b u x : ℝ) := exp (u*x) * exp (-b * |x|)
def factor (b u : ℝ) := 1/(b+u) + 1/(b-u)

variable {b u x s : ℝ}

theorem left_form (hx : x ≤ 0) (b u : ℝ) :
    envelope b u x = exp ((b+u)*x) := by
  rw [envelope,abs_of_nonpos hx,← exp_add]
  congr 1
  ring

theorem right_form (hx : 0 ≤ x) (b u : ℝ) :
    envelope b u x = exp ((u-b)*x) := by
  rw [envelope,abs_of_nonneg hx,← exp_add]
  congr 1
  ring

theorem tail_integrable (h : |u| < b) : Integrable (envelope b u) := by
  have hu := abs_lt.mp h
  rw [← integrableOn_univ,← union_compl_self (Iic (0:ℝ)),compl_Iic,integrableOn_union]
  refine ⟨(integrableOn_exp_mul_Iic (a:=b+u) (by linarith) 0).congr_fun
    (fun x hx => (left_form hx b u).symm) measurableSet_Iic,?_⟩
  exact (integrableOn_exp_mul_Ioi (a:=u-b) (by linarith) 0).congr_fun
    (fun x hx => (right_form (le_of_lt hx) b u).symm) measurableSet_Ioi

theorem tail_iff : Integrable (envelope b u) ↔ |u| < b := by
  refine ⟨fun h => abs_lt.mpr ⟨?_,?_⟩,tail_integrable⟩
  · by_contra bad
    have hh := le_of_not_gt bad
    have hi : IntegrableOn (fun _ => (1:ℝ)) (Iic (0:ℝ)) := by
      apply (h.integrableOn (s:=Iic 0)).mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [norm_one,left_form hx,one_le_exp_iff]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hx
    simp [integrableOn_const] at hi
  · by_contra bad
    have hh := le_of_not_gt bad
    have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioi (0:ℝ)) := by
      apply (h.integrableOn (s:=Ioi 0)).mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_one,right_form (le_of_lt hx),one_le_exp_iff]
      exact mul_nonneg (sub_nonneg.mpr hh) (le_of_lt hx)
    simp [integrableOn_const] at hi

theorem left_tail (h : |u| < b) (hx : x ≤ 0) :
    (∫ t in Iic x, envelope b u t) = exp ((b+u)*x)/(b+u) := by
  have hu := abs_lt.mp h
  rw [← integral_exp_mul_Iic (a:=b+u) (by linarith) x]
  exact setIntegral_congr_fun measurableSet_Iic (fun _ ht => left_form (le_trans ht hx) b u)

theorem right_tail (h : |u| < b) (hx : 0 ≤ x) :
    (∫ t in Ioi x, envelope b u t) = exp (-(b-u)*x)/(b-u) := by
  have hu := abs_lt.mp h
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t => exp ((u-b)*t))
    (fun _ ht => right_form (hx.trans (le_of_lt ht)) b u),
    integral_exp_mul_Ioi (by linarith),show u-b = -(b-u) by ring,neg_div_neg_eq]

theorem tail_integral (h : |u| < b) :
    (∫ t, envelope b u t) = factor b u := by
  rw [← integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic (tail_integrable h),
      compl_Iic,left_tail h le_rfl,right_tail h le_rfl]
  simp [factor]

theorem factor_pos (h : |u| < b) : 0 < factor b u := by
  have hu := abs_lt.mp h
  exact add_pos (one_div_pos.mpr (by linarith)) (one_div_pos.mpr (by linarith))

theorem factor_even (b u : ℝ) : factor b (-u) = factor b u := by
  simp [factor,sub_eq_add_neg,add_comm]

theorem inside (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1) : |s-1/2| < b :=
  abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem exact_factor : factor 1 (1/2) = 8/3 := by norm_num [factor]

end Quantitative
