import Axis.CellWide

/-! Equality with the inherited matching expansion for every original
pole. This lemma concerns the combinatorial side alone. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {W : Diagram n L} {D : Spectrum G Ω} (h : ∑ v, L.archWeight v = 1)
    (X : Divisor n L) (u : circle X D)
include h u

theorem poly_identity :
    poly X D univ = Quantitative.intrinsic D (widthsOf X) (rim X) := by
  have z := value_identity _ _ ((circle_table X D).mp u)
  rw [← poly_table,← widths_table,show embedTable (pinTable X) (other X) = pinOnly X from rfl,
    poly_keep X D h,widths_keep X h] at z
  exact z

theorem inertia_chart (w : WideLaw W D) :
    Inertia (core (base W) (other X) (fan X)).diagram D := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp ((circle_table X D).mp u)
  exact core_inertia _ _ h (base_wide w) t c

theorem unit_fields (f : ForestLaw W D) (d : EffectiveLaw W D) (m : UnitObject W) :
    Quantitative.EulerData (core (base W) (other X) (fan X)).diagram D 1 := by
  rw [← normalized W m]
  exact third h f d X u

end RimEuler.Cells
