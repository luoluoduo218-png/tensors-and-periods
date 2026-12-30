import Ring.Example
/-! The four displayed rows are specializations of the general theorem. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

namespace Isolate
variable {j : J} {ω : ℝ} {p : Signed (Gal K)}
    (h : Source F j ω p) (s : ℝ)
include h
theorem row3 {W : Diagram 0 (level K)} (a : FrameInput W F 0) (m : UnitObject W) :
    chi W (exampleAt 0 p s) = -2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := table_odd h a m s rfl

theorem row4 {W : Diagram 1 (level K)} (a : FrameInput W F 0) (m : UnitObject W) :
    chi W (exampleAt 1 p s) = 2 * (F.mult j ω:ℝ)^2 - 2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  rw [table_even h a m s (k:=2) rfl]
  norm_num

theorem row5 {W : Diagram 2 (level K)} (a : FrameInput W F 0) (m : UnitObject W) :
    chi W (exampleAt 2 p s) = -2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := table_odd h a m s rfl

theorem row6 {W : Diagram 3 (level K)} (a : FrameInput W F 0) (m : UnitObject W) :
    chi W (exampleAt 3 p s) = -2 * (F.mult j ω:ℝ)^3 - 2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  rw [table_even h a m s (k:=3) rfl]
  norm_num

omit h in
theorem witnesses {W : Diagram n (level K)}
    (cardinal : ∃ p, Source F j ω p) (a : FrameInput W F 0) (m : UnitObject W) :
    ∃ X Y : Divisor n (level K), circle X F.spectrum ∧ circle Y F.spectrum ∧
      (∀ i g t, 0 ≤ (rim X i g).val t) ∧ (∀ i g t, 0 ≤ (rim Y i g).val t) ∧
      widthsOf X = 0 ∧ widthsOf Y = 0 ∧
      costs F.spectrum (rim X) = costs F.spectrum (rim Y) ∧
      T X F ≠ T Y F ∧ chi W X ≠ chi W Y := by
  obtain ⟨u,b⟩ := cardinal
  exact ⟨exampleAt n u 0,exampleAt n u (Real.pi/ω),exhibit_circle _ _ _,exhibit_circle _ _ _,
    wave_effective b.effective _,wave_effective b.effective _,distinct b a m⟩

end Isolate
end RingPaper
