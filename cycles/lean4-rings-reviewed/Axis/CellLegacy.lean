import Axis.CellWide

/-! A direct specialization for the previous interface. No change of
coordinates at all when all non-fan exterior thicknesses are literally zero.
We also identify the two mapping cones for every actual place table. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (W : Diagram n L)

private theorem cone_at_top {A B C : Divisor n L} (h : LEq A B) (k : LEq A C) (e : B = C) :
    mappingCone (W.up h) = mappingCone (W.up k) := by
  subst C
  rfl

theorem place_slot (x : Div n L M) (b : Outside n G) (p : Pin n L M) :
    slot W (embedTable (p.lower x) b) p.axis (fromTable L M p.pole)
        (from_effective _ _ _ p.effective) =
      p.slot x (restrict (base W) b).diagram := by
  have top : increase (embedTable (p.lower x) b) p.axis (fromTable L M p.pole) =
      embedTable x b := by rw [from_increase,Paper.restore]
  rw [Pin.actual]
  have h : LEq (embedTable (p.lower x) b) (embedTable x b) :=
    (positive _ _ _ (from_effective _ _ _ p.effective)).trans (by rw [top]; exact LEq.refl _)
  exact cone_at_top W (positive _ _ _ (from_effective _ _ _ p.effective)) h top

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {W} {D : Spectrum G Ω} (h : ∑ v, L.archWeight v = 1)
    (f : ForestLaw W D) (d : EffectiveLaw W D)

include h

theorem original_values (x : Div n L M) (A : Finset (Edge n)) :
    AllPairs.matching D x 0 A = Paper.matching D x A := by
  have e := actual_matching 0 (silent_zero D) h x A
  rwa [put_zero] at e

include f in
theorem legacy_forest : Paper.ForestRR (restrict (base W) 0).diagram D := by
  intro m x g
  have u := actual_graph 0 (silent_zero D) x
  rw [put_zero] at u
  have p := (AllPairs.forest_iff _ _).mp (base_forest f) x 0 (by rwa [u])
  rw [original_values h] at p
  exact p

include d in
theorem legacy_deletion : Paper.DeletionRR (restrict (base W) 0).diagram D := by
  intro m x i P hp g
  have u := actual_graph 0 (silent_zero D) x
  rw [put_zero] at u
  have p := (effective_iff _ _).mp (base_effective d) x 0 i P hp (by rwa [u])
  rw [original_values h] at p
  exact p

include f

include d in
theorem literal :
    Quantitative.EulerData (restrict (base W) 0).diagram D (lambda W) := by
  rw [reference_length]
  exact Paper.from_print (legacy_forest h f) (legacy_deletion h d) h

theorem literal_by_cone (a : SlotLaw W D) :
    Quantitative.EulerData (restrict (base W) 0).diagram D (lambda W) :=
  literal h f (from_slot h f a)

end RimEuler.Cells
