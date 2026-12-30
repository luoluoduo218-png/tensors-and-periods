import Pad.Balance
import ATG.Fourier

/-! Real balanced transform at w = iu (Vol. I) and w = s - 1/2 (Artin).
The two complex phases are compared before integrating. -/
set_option autoImplicit false
noncomputable section
open Real Finset MeasureTheory ATG ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] {m : ℕ} {a : ℝ} {f : Test G}

def mode (ρ : G →* Spectral.Mat m) (f : Test G) (w : ℂ)
    (i j : Fin m) (g : G) (t : ℝ) : ℂ :=
  Complex.exp (w*t) * (f g t : ℂ) * ρ g⁻¹ i j

theorem mode_continuous (ρ : G →* Spectral.Mat m) (h : Decay a f) (w : ℂ)
    (i j : Fin m) (g : G) : Continuous (mode ρ f w i j g) :=
  ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
    (Complex.continuous_ofReal.comp (h.smooth g).continuous)).mul continuous_const

theorem mode_integrable (ρ : G →* Spectral.Mat m) (h : Decay a f) {w : ℂ}
    (hw : |w.re| < a) (i j : Fin m) (g : G) :
    Integrable (mode ρ f w i j g) := by
  apply ((expTail (sub_pos.mpr hw)).const_mul (size a 0 f)).mul_const
    ‖ρ g⁻¹ i j‖ |>.mono' (mode_continuous ρ h w i j g).aestronglyMeasurable
  filter_upwards with t
  rw [mode,norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ exp (|w.re| * |t|) * (size a 0 f * exp (-a * |t|)) := by
      refine mul_le_mul (exp_le_exp.mpr ?_) (h.at_zero g t) (abs_nonneg _) (exp_pos _).le
      rw [← abs_mul]
      exact le_abs_self _
    _ = _ := by rw [mul_left_comm,← exp_add]; congr 2; ring

variable [Fintype G]

def transform (ρ : G →* Spectral.Mat m) (f : Test G) (w : ℂ) : Spectral.Mat m :=
  fun i j => (Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t, mode ρ f w i j g t

def artinMatrix (ρ : G →* Spectral.Mat m) (f : Test G) (s : ℂ) : Spectral.Mat m :=
  transform ρ f (s-1/2)

def packet (D : Spectrum G Ω) (f : Test G) : D.Array :=
  fun z => transform (D.rep z) f (Complex.I * D.freq z)

theorem phase (u : ℝ) : (⟨1/2,u⟩ : ℂ) - 1/2 = Complex.I * u := by
  have E := Complex.re_add_im (⟨1/2,u⟩ : ℂ)
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at E
  linear_combination -E

theorem on_line (ρ : G →* Spectral.Mat m) (f : Test G) (u : ℝ) :
    artinMatrix ρ f ⟨1/2,u⟩ = transform ρ f (Complex.I * u) := by
  rw [artinMatrix,phase]

variable (D : Spectrum G Ω)

omit [Fintype G] in
theorem balanced_mode (x : Signed G) (z : Ω) (i j : Fin (D.dim z)) (g : G) (t : ℝ) :
    mode (D.rep z) (balancedTest x) (Complex.I * D.freq z) i j g t =
      D.signal z i j x g t := by
  have e : Complex.I * D.freq z * (t:ℂ) + ((t/2:ℝ) : ℂ) = D.point z * t := by
    rw [← phase,Complex.ofReal_div,Complex.ofReal_ofNat,Spectrum.point]
    ring
  simp only [mode,balancedTest,balance,Spectrum.signal,wave,Complex.real_smul,
    Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_exp,← e,Complex.exp_add]
  ring

theorem packet_balanced (x : Signed G) : packet D (balancedTest x) = D.fourier x := by
  ext z i j : 3
  simp only [packet,transform,balanced_mode,D.matrix]

theorem packet_seam (h : Decay a f) (ha : 1/2 < a) :
    D.fourier (seamOf f h ha) = packet D f := by
  rw [← packet_balanced,seamOf_balanced]

theorem packet_neg (f : Test G) : packet D (-f) = -packet D f := by
  have E (z : Ω) (i j : Fin (D.dim z)) (w : ℂ) (g : G) (t : ℝ) :
      mode (D.rep z) (-f) w i j g t = -mode (D.rep z) f w i j g t := by
    simp [mode]
  ext z i j : 3
  simp only [packet,transform,E,integral_neg,Finset.sum_neg_distrib,smul_neg,
    Pi.neg_apply,Matrix.neg_apply]

end Quantitative
