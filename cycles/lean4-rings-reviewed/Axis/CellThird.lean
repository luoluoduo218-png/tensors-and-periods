import Axis.CellSigned
import Axis.Primary

/-! The two published formulas specialize by restriction. The result is
EulerData for the actual place subdiagram and all three conclusions for
arbitrary original poles. The trace and interpolation are not needed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {W : Diagram n L} {D : Spectrum G Ω} (h : ∑ v, L.archWeight v = 1)
    (f : ForestLaw W D) (d : EffectiveLaw W D) (X : Divisor n L) (u : circle X D)

include f in
omit [MeasurableSingletonClass G] in
theorem base_forest : ForestTheorem (base W) D := by
  intro m Y c g
  have p := f (embedTable Y c) (by rwa [graph_table])
  rw [term_table,reference_length,poly_table] at p
  exact p

include d in
omit [MeasurableSingletonClass G] in
theorem base_effective : EffectiveTheorem (base W) D := by
  intro m Y c i P hp g
  have p := d (embedTable Y c) i (fromTable L m P) (from_effective L m P hp)
    (by rwa [Erasable,graph_table])
  rw [from_increase,term_table,term_table,reference_length,from_mass,poly_table] at p
  exact p

include f u in
theorem forest_zero (i : Edge n) (z : D.fourier (rim X i) = 0) :
    HasSum (termAt W X) (lambda W * poly X D univ) :=
  f X (Graph.leaf_acyclic (broken X D u i z))

include h d u

theorem original_width :
    HasSum (termAt W X)
      (χ (core (base W) (other X) (fan X)).diagram (widthsOf X) (rim X)) := by
  have t := AllPairs.original_width h (base_effective d) (pinTable X) (other X)
    ((circle_table _ _).mp u)
  rw [global_at,← widths_table,show embedTable (pinTable X) (other X) = pinOnly X from rfl,
    widths_keep _ h] at t
  have z := (has_value (base W) (pinTable X) (other X)).unique t
  rw [← compressed d X u h] at z
  exact z ▸ sums W X

theorem equally_wide (Y : Divisor n L) (r : X.profile = Y.profile) (e : widthsOf X = widthsOf Y) :
    chi W X = chi W Y := by
  have v : circle Y D := by unfold circle at *; rwa [← r]
  have l := (sums W X).unique (original_width h d X u)
  have m := (sums W Y).unique (original_width h d Y v)
  rw [l,m,e]
  unfold other fan rim
  rw [r]

include f

theorem third : Quantitative.EulerData
    (core (base W) (other X) (fan X)).diagram D (lambda W) := by
  rw [reference_length]
  exact AllPairs.third h (base_forest f) (base_effective d) (pinTable X) (other X)
    ((circle_table _ _).mp u)

theorem three_fields :
    Quantitative.EulerData (core (base W) (other X) (fan X)).diagram D (lambda W) ∧
    HasSum (termAt W X) (χ (core (base W) (other X) (fan X)).diagram (widthsOf X) (rim X)) ∧
    (∀ i (P : Pole L), HasSum (fun j => termAt W (increase X i P) j - termAt W X j)
      (lambda W * mass P * poly X D (univ.erase i))) ∧
    (∀ i, D.fourier (rim X i) = 0 → HasSum (termAt W X) (lambda W * poly X D univ)) :=
  ⟨third h f d X u,original_width h d X u,equation_four d X u,forest_zero f X u⟩

end RimEuler.Cells
