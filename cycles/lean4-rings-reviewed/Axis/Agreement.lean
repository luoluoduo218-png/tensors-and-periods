import Axis.Three

/-! Compare the two price computations on the same cohomology
representatives. Only the printed route, when asked for existence of
the finite representatives, needs the separate finiteness result. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (X : Div n L M) (b : Outside n G) (p : Pin n L M)
    (g : Graph.forest (Graph.subgraph (gamma D X b) (univ.erase p.axis)))

include g

theorem price_print (d : DeletionRR S D)
    (c : FiniteH S.embed (p.slot X (restrict S b).diagram)) :
    euler S.len (n+4) c = normalization S * p.mass * matching D X b (univ.erase p.axis) := by
  have z := d (p.lower X) b p.axis p.pole p.effective (by rwa [cut_graph])
  have keep := match_plus D (p.lower X) b p.axis p.pole
  rw [Paper.restore] at z keep
  rw [keep]
  exact (pin_difference (restrict S b).diagram p X c).trans z

theorem lens_price (d : DeletionRR S D) (l : SlotFinite (restrict S b).diagram) :
    ∃ c : FiniteH S.embed (p.slot X (restrict S b).diagram),
        euler S.len (n+4) c = normalization S * p.mass * matching D X b (univ.erase p.axis) := by
  obtain ⟨c⟩ := l p X
  exact ⟨c,price_print X b p g d c⟩

theorem price_active (h : ∑ v, L.archWeight v = 1) (u : UnitSections S)
    (a : ActiveForests S D) (c : FiniteH S.embed (p.slot X (restrict S b).diagram)) :
    euler S.len (n+4) c = normalization S * p.mass * matching D X b (univ.erase p.axis) := by
  obtain ⟨r,t⟩ := actual_cone h u a X b p g
  exact (unique S.len _ c r).trans t

end AllPairs
end RimEuler
