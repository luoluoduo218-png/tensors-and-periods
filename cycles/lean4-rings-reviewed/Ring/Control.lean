import Conv
import Pad.Positive

/- A direct signed example outside the guard of old convolution. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open ATG.Cycle.Fine.Analytic
open Quantitative Quantitative.Obstruction
namespace RingPaper.Control

theorem pulse_notCut : ¬ Cut (-pulse) := by
  intro h
  have hn : 0 ≤ ∫ t, balancedTest (-pulse) () t :=
    integral_nonneg (fun t => mul_nonneg (exp_pos _).le ((h ()).2 t))
  rw [← centre,map_neg,Pi.neg_apply,Matrix.neg_apply,Complex.neg_re,centre] at hn
  exact not_le_of_gt (neg_lt_zero.mpr pulse_pos) hn

theorem outside : conv (-pulse) pulse ≠ convolve (-pulse) pulse := by
  have h : convolve (-pulse) pulse = 0 := by simp [convolve,pulse_notCut]
  rw [h]
  intro e
  have hr : ((node 0).fourier pulse () (0 : Fin 1) (0 : Fin 1)) ≠ 0 := by
    intro r
    have k := pulse_pos
    rw [← centre,r,Complex.zero_re] at k
    exact (lt_irrefl _) k
  have H := fourier_conv (node 0) (-pulse) pulse ()
  rw [e,map_zero,map_neg,Pi.zero_apply,Pi.neg_apply] at H
  have k := congrArg (fun m : ATG.Spectral.Mat 1 => m 0 0) H.symm
  let M : ATG.Spectral.Mat 1 := (node 0).fourier pulse ()
  change ∑ i : Fin 1, M 0 i * (-M) i 0 = 0 at k
  simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.neg_apply,Matrix.zero_apply] at k
  exact mul_ne_zero hr (neg_ne_zero.mpr hr) k

theorem quarter_shift (a : Signed Unit) :
    (node Example.freq).fourier (shift 4 a) () = Complex.I • (node Example.freq).fourier a () := by
  rw [fourier_shift]
  have phase : Complex.exp (Complex.I * (((node Example.freq).freq () : ℂ) * ((4:ℝ):ℂ))) =
      Example.spin 4 := by
    simp only [node,Example.spin,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [mul_comm Complex.I]
  rw [phase, Example.spin_quarter]

end RingPaper.Control
