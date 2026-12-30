import Pad.Mass

/-! Sharp threshold for the estimates at infinity. No coherent choice
or measurability of the interpolation family in T is required. -/
set_option autoImplicit false
noncomputable section
open Real Filter Topology ATG.Cycle.Fine.Analytic
namespace Quantitative

theorem right_rate (a : ℝ) :
    Tendsto (fun T : ℝ => exp (a * |T| - T/2)) atTop (𝓝 0) ↔ a < 1/2 := by
  constructor
  · intro h
    by_contra bad
    have e := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
    obtain ⟨t,ht,ht'⟩ := (e.and (eventually_ge_atTop 0)).exists
    change exp (a * |t| - t/2) < 1 at ht
    rw [abs_of_nonneg ht',exp_lt_one_iff] at ht
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt bad) ht']
  · intro h
    have w := tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr h) (tendsto_id (α:=ℝ)))
    apply w.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [Function.comp_apply,id_eq,abs_of_nonneg ht]
    congr 1
    ring

theorem left_rate (a : ℝ) :
    Tendsto (fun T : ℝ => exp (a * |T| + T/2)) atBot (𝓝 0) ↔ a < 1/2 := by
  rw [← right_rate]
  constructor
  · intro h
    simpa [Function.comp_def,sub_eq_add_neg,neg_div] using h.comp tendsto_neg_atTop_atBot
  · intro h
    simpa [Function.comp_def,sub_eq_add_neg,neg_div] using h.comp tendsto_neg_atBot_atTop

theorem squeezed {m r : ℝ → ℝ} {l : Filter ℝ} (hr : Tendsto r l (𝓝 0))
    (c : ℝ) (hm : ∀ T, |m T| ≤ c * r T) : Tendsto m l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (g:=fun T => c * r T) (Eventually.of_forall ?_) ?_
  · intro T
    simpa only [Real.norm_eq_abs] using hm T
  · simpa using hr.const_mul c

variable {G : Type} [Group G] [Fintype G] {a b : ℝ} {E : ℝ → Set ℝ} {k : ℕ}
  {C : ℕ → ℝ} {f : Test G} {P : ℝ → Test G}

theorem endpoint_limits (h : ∀ T, Output a b T (E T) k C f (P T))
    (hf : Decay a f) (ha : a < 1/2) (hb : 1/2 < b) :
    Tendsto (fun T => (seam G).μ ((h T).toSeam hb)) atTop (𝓝 0) ∧
    Tendsto (fun T => (seam G).ν ((h T).toSeam hb)) atBot (𝓝 0) := by
  exact ⟨squeezed ((right_rate a).mpr ha) (scale a b k C f)
    (fun T => ((h T).masses hf hb).1),
    squeezed ((left_rate a).mpr ha) (scale a b k C f)
    (fun T => ((h T).masses hf hb).2)⟩

end Quantitative
