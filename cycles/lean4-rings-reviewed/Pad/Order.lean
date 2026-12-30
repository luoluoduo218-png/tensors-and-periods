import Pad.Artin
import Pad.Padding
import ATG.ArtinCycle

/-! The loss k is chosen once, before the control, representative, twist
and polygon. The actual order of Z.space j is j + 1. -/
set_option autoImplicit false
noncomputable section
open NumberField ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
namespace Quantitative

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {k : ℕ} {C : ℕ → ℝ}

def index (k : ℕ) := k - 1

theorem control_order (Z : ZeroCount F) (j : ℕ) : (Z.space j).k = j + 1 := rfl

theorem first_index (Z : ZeroCount F) (k j : ℕ) :
    k ≤ (Z.space j).k ↔ index k ≤ j := by
  rw [control_order,index]
  omega

theorem selected_order (Z : ZeroCount F) (k : ℕ) :
    (Z.space (index k)).k = max 1 k := by
  rw [control_order,index]
  omega

def Fixed.onLevel (I : Fixed F.spectrum k C) (Z : ZeroCount F) :
    Padding (Z.space (index k)) :=
  I.padding _ ((first_index Z k _).mpr le_rfl)

theorem on_all_levels (H : VolumeI F.spectrum) :
    ∃ j c, 0 ≤ c ∧ ∀ Z : ZeroCount F, ∀ i ≥ j,
      ∃ T : Padding (Z.space i), T.C = c := by
  obtain ⟨k,C,I⟩ := H.fixed
  exact ⟨index k,liftCost C,cost_nn C,fun Z i hi =>
    ⟨I.padding _ ((first_index Z k i).mpr hi),rfl⟩⟩

theorem second_gap_artin (H : Artin65 F) :
    ∃ j c, 0 ≤ c ∧ ∀ Z : ZeroCount F, ∀ i ≥ j,
      ∃ T : Padding (Z.space i), T.C = c :=
  on_all_levels (volume_of_artin F H)

end Quantitative
