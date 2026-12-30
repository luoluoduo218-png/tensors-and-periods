import Axis.Sample

/-! Exercise the numerical non-uniqueness on a fully live simple
cycle of every length with fixed seam data and arbitrary real widths. -/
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


local instance measureCircle : MeasurableSpace Two := ⊤
local instance singletonCircle : MeasurableSingletonClass Two := ⟨fun _ => trivial⟩

def cycleInput (v : Edge n → ℝ) :=
  realize layer 0 v (fun _ => copy nonzero_input) 0

theorem calibrated (v : Edge n → ℝ) : adjusted (cycleInput v) 0 = v := by
  rw [widths_eq]
  funext i
  rw [full,cycleInput,realizes normalized,no_fee,add_zero]

theorem vary_constant (v : Edge n → ℝ) (s r : ℝ) :
    predict sample s r (cycleInput v) 0 - predict sample s 0 (cycleInput v) 0 = r := by
  apply free_constant
  · exact (rim_iff _ _ _).mpr ⟨clean_zero _ rfl,silent_zero _⟩
  · exact fun _ => live_input

theorem no_prescribed_answer (v : Edge n → ℝ) (s t : ℝ) :
    ∃ r : ℝ, predict sample s r (cycleInput v) 0 ≠ t := by
  by_cases e : predict sample s 0 (cycleInput v) 0 = t
  · exact ⟨1,by linarith [vary_constant v s 1]⟩
  · exact ⟨0,e⟩

end Diagnostic

end AllPairs
end RimEuler
