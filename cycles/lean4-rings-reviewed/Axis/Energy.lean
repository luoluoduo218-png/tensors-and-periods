import Axis.Gamma
import ATG.ArtinCycle

/-! Cost zero iff null on an actual number-field spectrum. The
forward implication explicitly requires convergence to exclude
the totalized value of a divergent tsum. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative

namespace RimEuler
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ} {M : ℝ}
    {R : Complexes n (seam (Gal K)) (level K)}

theorem null_iff {G Ω : Type} [Group G] [Fintype G]
    (D : Spectrum G Ω) (x : Signed G)
    (s : Summable fun z => ATG.Spectral.hs (D.fourier x z)^2) :
    quadratic D x = 0 ↔ D.fourier x = 0 := by
  constructor
  · intro h
    have sum0 : (∑' z, ATG.Spectral.hs (D.fourier x z)^2) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    ext z i j : 3
    have r := s.le_tsum z fun _ _ => sq_nonneg _
    rw [sum0,ATG.Spectral.square] at r
    have b : ‖D.fourier x z i j‖ ^ 2 ≤ 0 :=
      (single_le_sum (f:=fun k => ‖D.fourier x z i k‖^2) (fun _ _ => sq_nonneg _)
        (mem_univ j)).trans ((single_le_sum (f:=fun k => ∑ m, ‖D.fourier x z k m‖^2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
  · intro h
    simp [quadratic,h,ATG.Spectral.hs]

theorem field_null (Z : ZeroCount F) (x : Signed (Gal K)) :
    Paper.cost F.spectrum x = 0 ↔ F.spectrum.fourier x = 0 := by
  rw [Paper.cost_eq]
  exact null_iff _ x (Z.energy_converges x)

theorem field_support (Z : ZeroCount F) (X : Div n (level K) M) (s : Side n) :
    pair s ∈ Paper.gamma F.spectrum X ↔ Paper.price F.spectrum X (pair s) ≠ 0 := by
  rw [Paper.live_pair,Paper.pair_price]
  exact not_congr (null_iff _ _ (Z.energy_converges _)).symm


end RimEuler
