import Axis.CellWide

/-! Diagnostic reverse implication. Only the diagnostic root imports this
file. The slot finiteness here is a separate hypothesis from exact inclusion. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Test
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (W : Diagram n L) (D : Spectrum G Ω)

def FiniteCuts :=
  ∀ (X : Divisor n L) i (P : Pole L) (hp : Effective P), Erasable X i D →
    Nonempty (FiniteH W.embed (slot W X i P hp))

omit [MeasurableSingletonClass G] in
theorem reverse (d : EffectiveLaw W D) (l : FiniteCuts W D) : SlotLaw W D := by
  intro _ i P p
  refine ⟨lambda W * mass P,?_⟩
  intro Y _ g
  obtain ⟨c⟩ := l _ _ _ p g
  rw [← effective_value Y i P d p g]
  exact ⟨c,slot_sum W Y i P p c⟩

theorem equivalence (h : ∑ v, L.archWeight v = 1) (f : ForestLaw W D) :
    SlotLaw W D ↔ EffectiveLaw W D ∧ FiniteCuts W D := by
  constructor
  · intro a
    refine ⟨from_slot h f a,?_⟩
    intro X i P p g
    obtain ⟨c,_⟩ := actual_slot X i h f a P p g
    exact ⟨c⟩
  · exact fun p => reverse W D p.1 p.2

end Test

end RimEuler.Cells
