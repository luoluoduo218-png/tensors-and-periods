import Conv.Decay

/-! The scalar Laplace transform on the critical line sends real
convolution to complex multiplication. No sign restriction on either line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real Finset
open ATG.Cycle.Fine.Analytic

namespace RingPaper

def signal (s : ℂ) (f : Line) (t : ℝ) : ℂ :=
  Complex.exp (s*t) * (f.val t : ℂ)

theorem signal_int {s : ℂ} (hs : s.re = 1/2) (f : Line) :
    Integrable (signal s f) := by
  have c := (show Rapid f.val from f.property).1.continuous
  refine (balanced_int f).norm.mono'
    (((continuous_const (y:=s)).mul Complex.continuous_ofReal).cexp.mul
      (Complex.continuous_ofReal.comp c)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  simp only [signal,balance,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,hs,mul_zero,sub_zero,Complex.norm_real,div_mul_eq_mul_div,one_mul,
    Real.norm_of_nonneg (exp_pos _).le,le_refl]

def coeff (s : ℂ) (f : Line) := ∫ t, signal s f t

theorem signal_line (s : ℂ) (f g : Line) (x : ℝ) :
    signal s (line f g) x = MeasureTheory.convolution (signal s f) (signal s g)
      (ContinuousLinearMap.mul ℝ ℂ) volume x := by
  change Complex.exp (s*x) * (↑(∫ y, f.val y * g.val (x-y)) : ℂ) =
    ∫ y, signal s f y * signal s g (x-y)
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have e : Complex.exp (s*x) = Complex.exp (s*y) * Complex.exp (s*((x-y:ℝ):ℂ)) := by
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [e,Complex.ofReal_mul,signal,signal]
  ring

theorem coeff_line {s : ℂ} (hs : s.re = 1/2) (f g : Line) :
    coeff s (line f g) = coeff s f * coeff s g := by
  unfold coeff
  simp_rw [signal_line]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (signal_int hs f) (signal_int hs g)

variable {G : Type} [Group G] [Fintype G]

theorem coeff_conv {s : ℂ} (hs : s.re = 1/2) (a b : Signed G) (g : G) :
    coeff s (conv a b g) = (Fintype.card G:ℝ)⁻¹ •
      ∑ j, coeff s (a j) * coeff s (b (j⁻¹*g)) := by
  have z (x : ℝ) : signal s (conv a b g) x = (Fintype.card G:ℝ)⁻¹ •
      ∑ j, signal s (line (a j) (b (j⁻¹*g))) x := by
    simp only [signal,conv,Submodule.coe_smul,Submodule.coe_sum,Pi.smul_apply,
      smul_eq_mul,sum_apply,Complex.ofReal_mul,Complex.ofReal_sum,Complex.real_smul]
    rw [mul_left_comm,Finset.mul_sum]
  change (∫ t, signal s (conv a b g) t) = _
  simp_rw [z]
  rw [integral_smul,integral_finset_sum _ (fun j _ => signal_int hs (line (a j) (b (j⁻¹*g))))]
  exact congrArg ((Fintype.card G:ℝ)⁻¹ • ·)
    (sum_congr rfl fun _ _ => coeff_line hs _ _)

end RingPaper
