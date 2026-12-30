import Slots.Payments
/-! Two distinct active labels with the same time. This is a test
of the numeric cap, not a counterexample in a cohomological frame. -/
set_option autoImplicit false
noncomputable section
open ATG.Cycle.Fine SlotBridge.Orbit
namespace RingPaper.Collision
abbrev Two := Multiplicative (Fin 2)
def chart : PrimeChart Two where
  inertia := ⊤
  frobenius := 1
  ramification := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one

def k : Label chart := (0, ⟨Multiplicative.ofAdd 1,by simp [chart]⟩)

theorem witness :
    colour chart k ≠ colour chart (base chart) ∧ dt chart 2 k = 0 ∧
    cap chart 2 0 k < bookContact chart 2 0 (fun _ _ => 1) (base chart) k := by
  have time : dt chart 2 k = 0 := by simp [dt,k]
  refine ⟨?_,time,collision _ _ _ _ _ time zero_lt_one⟩
  simp only [colour,k,base,PrimeChart.coset,zpow_zero,mul_one]
  change (Multiplicative.ofAdd (1 : Fin 2)) ≠ (1 : Two)
  decide
end RingPaper.Collision
