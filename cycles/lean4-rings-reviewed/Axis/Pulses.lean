import Axis.Freedom
import Pad.Positive

/-! A finite-group test with a genuine smooth seam. Two positive
balanced translates have opposite Fourier coefficients but their
masses at BOTH endpoints are positive. This spectrum is not Artin. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


namespace Diagnostic
open Quantitative Quantitative.Example
open Real MeasureTheory

def twoPulses := Example.single 0 1 + Example.single (0+8) 1

theorem twice : Decay 1 twoPulses :=
  (single_decay zero_lt_one _ _).add (single_decay zero_lt_one _ _)

def quiet := seamOf twoPulses twice (by norm_num)

theorem cancellation : (Obstruction.node freq).fourier quiet = 0 := by
  rw [quiet,packet_seam]
  ext z i j : 3
  cases z
  change Fin 1 at i j
  rw [Fin.eq_zero i,Fin.eq_zero j,coeff_eq,twoPulses,
      coeff_add (single_decay zero_lt_one _ _) (single_decay zero_lt_one _ _),
      single_coeff,single_coeff,turn]
  change _ = (0:ℂ)
  ring

theorem pulse_nn (t : ℝ) : 0 ≤ (quiet ()).val t := by
  rw [quiet,seamOf_value]
  refine mul_nonneg (exp_pos _).le ?_
  change 0 ≤ 1 * base () (-0+t) + 1 * base () (-(0+8)+t)
  exact add_nonneg (mul_nonneg zero_le_one (base_nn _)) (mul_nonneg zero_le_one (base_nn _))

theorem at_origin : 0 < (quiet ()).val 0 := by
  rw [quiet,seamOf_value]
  change 0 < exp (-(0/2)) * (1 * base () (-0+0) + 1 * base () (-(0+8)+0))
  refine mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg ?_ (mul_nonneg zero_le_one (base_nn _)))
  norm_num [base,bump,smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]

theorem positive_moment (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < moment s hs (quiet ()) := by
  refine integral_pos_of_integrable_nonneg_nonzero
    (f:=twisted s (quiet ()).val) (x:=0) ?_ (Line.integral _ hs) ?_ ?_
  · exact (continuous_const.mul continuous_id).rexp.mul (smooth _ _).continuous
  · exact fun t => mul_nonneg (exp_pos _).le (pulse_nn t)
  · exact (mul_pos (exp_pos _) at_origin).ne'

end Diagnostic

end AllPairs
end RimEuler
