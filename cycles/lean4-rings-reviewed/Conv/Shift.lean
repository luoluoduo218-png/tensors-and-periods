import Conv.Polar

/-! §8. Translation by s on the balanced side, so the real thickness
acquires the factor exp(-s/2). Valid for all signed smooth profiles. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real Finset RimEuler
open ATG.Cycle.Fine.Analytic
open scoped ContDiff

namespace RingPaper

theorem balance_translate (s : ℝ) (u : Line) :
    balance (fun t => exp (-s/2) * u.val (t-s)) = fun t => balance u.val (-s+t) := by
  funext t
  rw [balance,balance,← mul_assoc,← exp_add,
    show t/2 + -s/2 = (-s+t)/2 by ring, sub_eq_neg_add]

theorem rapid_translate (s : ℝ) (u : Line) :
    Rapid (fun t => exp (-s/2) * u.val (t-s)) := by
  obtain ⟨sm,a,pa,h⟩ := (show Rapid u.val from u.property)
  refine ⟨contDiff_const.mul (sm.comp (contDiff_id.sub contDiff_const)),a,pa,?_⟩
  intro n
  obtain ⟨B,b,H⟩ := h n
  refine ⟨B * exp (a*|s|), mul_nonneg b (exp_pos _).le, ?_⟩
  intro t
  have m : |t| ≤ |s| + |-s+t| := by
    simpa using abs_add_le s (-s+t)
  have d := mul_le_mul_of_nonneg_left m (show 0 ≤ a by linarith)
  rw [balance_translate,iteratedDeriv_comp_const_add]
  apply (H (-s+t)).trans
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) b

variable {G Ω : Type}

def shift (s : ℝ) (a : Signed G) : Signed G :=
  fun g => ⟨fun t => exp (-s/2) * (a g).val (t-s), rapid_translate _ _⟩

theorem shift_apply (s : ℝ) (a : Signed G) (g : G) (t : ℝ) :
    (shift s a g).val t = exp (-s/2) * (a g).val (t-s) := rfl

theorem shift_balanced (s : ℝ) (a : Signed G) :
    Quantitative.balancedTest (shift s a) =
      Quantitative.shift (-s) (Quantitative.balancedTest a) :=
  funext fun _ => balance_translate _ _

theorem shift_nonneg (s : ℝ) (a : Signed G) (h : ∀ g t, 0 ≤ (a g).val t) :
    ∀ g t, 0 ≤ (shift s a g).val t :=
  fun g t => mul_nonneg (exp_pos _).le (h g (t-s))

theorem shift_add (s r : ℝ) (a : Signed G) : shift s (shift r a) = shift (s+r) a := by
  funext g
  apply Subtype.ext
  funext t
  rw [shift_apply,shift_apply,shift_apply,← mul_assoc,← exp_add,
    show -s/2 + -r/2 = -(s+r)/2 by ring,sub_sub]

theorem shift_zero (a : Signed G) : shift 0 a = a := by
  funext g
  apply Subtype.ext
  funext t
  simp [shift_apply]

theorem shift_moment (s : ℝ) (a : Signed G) (g : G)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    moment r hr (shift s a g) = exp ((r-1/2)*s) * moment r hr (a g) := by
  change (∫ t, twisted r (shift s a g).val t) =
    exp ((r-1/2)*s) * ∫ t, twisted r (a g).val t
  have h (t : ℝ) : twisted r (shift s a g).val t =
      exp ((r-1/2)*s) * twisted r (a g).val (t-s) := by
    rw [twisted,twisted,shift_apply,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_sub_right_eq_self]

variable [Fintype G]

theorem shift_average (s : ℝ) (a : Signed G)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    average G r hr (shift s a) = exp ((r-1/2)*s) * average G r hr a := by
  simp only [ATG.Cycle.Fine.Analytic.average,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    shift_moment _ _ _ hr,← Finset.mul_sum]
  ring

variable [Group G] (D : Spectrum G Ω)

omit [Fintype G] in
theorem coeff_shift (s : ℝ) (a : Signed G) (z : Ω) (g : G) :
    coeff (D.point z) (shift s a g) =
      Complex.exp (Complex.I * ((D.freq z : ℂ) * (s : ℂ))) * coeff (D.point z) (a g) := by
  have h (t : ℝ) : signal (D.point z) (shift s a g) t =
      Complex.exp (Complex.I * ((D.freq z : ℂ) * (s : ℂ))) * signal (D.point z) (a g) (t-s) := by
    have k := Quantitative.phase (D.freq z)
    change D.point z - 1/2 = _ at k
    simp only [signal,shift_apply,Complex.ofReal_mul,Complex.ofReal_exp,← mul_assoc,
      ← Complex.exp_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
      Complex.ofReal_ofNat]
    rw [← k]
    congr 2
    ring
  unfold coeff
  simp_rw [h]
  rw [integral_const_mul,integral_sub_right_eq_self]

theorem fourier_shift (s : ℝ) (a : Signed G) (z : Ω) :
    D.fourier (shift s a) z =
      Complex.exp (Complex.I * ((D.freq z : ℂ) * (s : ℂ))) • D.fourier a z := by
  rw [matrix_coeff,matrix_coeff]
  simp_rw [coeff_shift, mul_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

theorem shift_hs (s : ℝ) (a : Signed G) (z : Ω) :
    ATG.Spectral.hs (D.fourier (shift s a) z) = ATG.Spectral.hs (D.fourier a z) := by
  have e : ‖Complex.exp (Complex.I * ((D.freq z : ℂ) * (s : ℂ)))‖ = 1 := by
    simp [Complex.norm_exp]
  simp only [fourier_shift, ATG.Spectral.hs, Matrix.smul_apply, smul_eq_mul, norm_mul,e,one_mul]

theorem quadratic_shift (s : ℝ) (a : Signed G) : quadratic D (shift s a) = quadratic D a := by
  simp only [quadratic,shift_hs]

end RingPaper
