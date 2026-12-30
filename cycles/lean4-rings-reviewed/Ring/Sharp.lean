import Ring.Square
import Conv.Polar
/-! §§1 and 7.1. Contractions of two paths. Cauchy–Schwarz in the
original normalization. The factor 2 is independent of the length of the cycle. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open ATG.Spectral Matrix
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}

variable {D : Spectrum G Ω} (s : SquareSummable D)
include s

theorem two_paths (x : Edge 1 → Signed G) :
    traceSum D x = polar D (conv (x 0) (x 1)) (conv (x 3) (flip (x 2))) := by
  change (∑' z, (complexTerm D x z).re) = _
  simp_rw [fourth_term]
  exact (polar_hasSum D s _ _).tsum_eq

theorem polar_abs (a b : Signed G) :
    |polar D a b| ≤ packetNorm D a * packetNorm D b := by
  let f := fun z => ((D.fourier b z)ᴴ * D.fourier a z).trace.re
  have partialBound (r : Finset Ω) : ∑ z ∈ r, ‖f z‖ ≤ packetNorm D a * packetNorm D b := by
    apply le_trans (b:=∑ z ∈ r, hs (D.fourier a z) * hs (D.fourier b z))
    · apply sum_le_sum
      intro z _
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by
        rw [mul_comm,← adjoint (D.fourier b z)]
        exact traceBound _ _)
    apply le_of_sq_le_sq _ (mul_nonneg (packetNorm_nonneg _ _) (packetNorm_nonneg _ _))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq r (fun z => hs (D.fourier a z))
      (fun z => hs (D.fourier b z))).trans (mul_le_mul (energy_partial s a r) (energy_partial s b r)
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have t : Summable (fun z => ‖f z‖) := summable_of_sum_le (fun _ => norm_nonneg _) partialBound
  rw [← Real.norm_eq_abs,← (polar_hasSum D s a b).tsum_eq]
  exact (norm_tsum_le_tsum_norm t).trans (t.tsum_le_of_sum_le partialBound)

theorem sharp_of_submul (sub : ∀ a b, quadratic D (conv a b) ≤ quadratic D a * quadratic D b)
    (x : Edge n → Signed G) :
    |traceSum D x| ≤ 2 * Real.sqrt (∏ i, costs D x i) := by
  rw [trace_polar D s]
  refine (polar_abs s _ _).trans ?_
  have r := path_le _ (energy_nn D) sub x
  have h : 0 ≤ ∏ i, costs D x i := prod_nonneg fun _ _ => costs_nn _ _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,packetNorm_square,packetNorm_square,Real.sq_sqrt h,
    Fin.prod_univ_castSucc (n:=n+2)]
  unfold costs close
  nlinarith [mul_le_mul_of_nonneg_right r (energy_nn D (x (Fin.last (n+2))))]

omit s
open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {V : Diagram 1 (level K)}

theorem formula13 (a : FrameInput V F 0) (u : 0 < lambda V)
    (x : Edge n → Signed (Gal K)) :
    |traceSum F.spectrum x| ≤ 2 * Real.sqrt (∏ i, costs F.spectrum x i) :=
  sharp_of_submul a.count.energy_converges (submultiplicative a u) x

end RingPaper
