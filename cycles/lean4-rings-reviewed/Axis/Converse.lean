import Axis.Agreement

/-! Logical check on the size of the two inputs. For the UNshifted
zero- and one-cut cases, effective deletion plus the finite-slot
statement imply the needed active result. This file is downstream
of both proofs and cannot be used in them. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

def FiniteCuts (S : System n L) (D : Spectrum G Ω) :=
  ∀ {m : ℝ} (p : Pin n L m) (X : Div n L m) (b : Outside n G),
    Graph.forest (Graph.subgraph (gamma D X b) (univ.erase p.axis)) →
      Nonempty (FiniteH S.embed (p.slot X (restrict S b).diagram))

omit [MeasurableSingletonClass G] in
theorem finite_cuts (a : ActiveForests S D) : FiniteCuts S D := by
  intro m p X b g
  obtain ⟨_,t⟩ := a (some p) X b
  obtain ⟨c,_⟩ := t X b ⟨fun _ _ => rfl,fun _ _ => rfl⟩ g
  exact ⟨c⟩

theorem active_of_print (f : ForestRR S D) (d : DeletionRR S D) (k : FiniteCuts S D) :
    ActiveForests S D := by
  intro m q X b
  cases q with
  | none =>
    refine ⟨normalization S,?_⟩
    intro Y c _ g
    have a : Graph.forest (gamma D Y c) := by simpa [active,Graph.subgraph] using g
    refine ⟨reps (restrict S c).diagram (L.atBand m Y),?_⟩
    exact f Y c a
  | some p =>
    refine ⟨normalization S * p.mass,?_⟩
    intro Y c _ g
    obtain ⟨r⟩ := k p Y c g
    exact ⟨r,price_print Y c p g d r⟩

theorem active_iff (h : ∑ v, L.archWeight v = 1) (u : UnitSections S) :
    ActiveForests S D ↔ ForestRR S D ∧ DeletionRR S D ∧ FiniteCuts S D :=
  ⟨fun a => ⟨forest_from_active h u a,deletion_from_active h u a,finite_cuts a⟩,
    fun ⟨f,d,k⟩ => active_of_print f d k⟩

end AllPairs
end RimEuler
