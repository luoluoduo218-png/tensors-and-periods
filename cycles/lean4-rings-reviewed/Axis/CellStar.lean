import Axis.CellSlot
import Axis.Centered

/-! Calibration on a star, freezing the entire pole at the inactive
axis, including its time component. Neither endpoint has a live cycle. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (X : Divisor n L) (i : Edge n) (D : Spectrum G Ω)

def star : Divisor n L :=
  let F := fun a => if i ∈ key a then X.profile a else 0
  ⟨fun j => if j = i then X.pole j else (1 - fees F j) • arch L,F⟩

omit [MeasurableSingletonClass G] in
theorem star_frozen : unchanged X i (star X i) :=
  ⟨by simp [star],fun a h => by simp [star,h]⟩

theorem spokes : ∀ e ∈ graph (star X i) D, i ∈ e := by
  classical
  intro e he
  obtain ⟨s,t,rfl⟩ := mem_image.mp he
  by_contra a
  have r := (mem_filter.mp t).2
  exact r (by simp [Paper.transform_eq,star,a])

theorem star_forest : Graph.forest (graph (star X i) D) :=
  Graph.centered (simple _ _) (spokes X i D)

theorem star_erasable : Erasable (star X i) i D := by
  apply (Graph.subcriterion _ _ (simple _ _)).mp
  rw [Graph.erase_center (spokes X i D)]
  exact ⟨by simp [Graph.simple],by simp⟩

variable {D} {W : Diagram n L} (h : ∑ v, L.archWeight v = 1)
    (f : ForestLaw W D) (a : SlotLaw W D)

include h

theorem star_unit (D : Spectrum G Ω) :
    poly (star X i) D (univ.erase i) = 1 := by
  rw [poly,Graph.no_edges (Graph.erase_center (spokes X i D))]
  apply prod_eq_one
  intro j hj
  simp only [widthsOf,star,if_neg (mem_erase.mp hj).1,mass_smul,arch_mass h,mul_one]
  ring

include f

theorem star_difference (P : Pole L) :
    chi W (increase (star X i) i P) - chi W (star X i) = lambda W * mass P := by
  have z := star_forest X i D
  rw [forest_value (increase (star X i) i P) f z,forest_value _ f z,← mul_sub,derivative,star_unit X i h D,mul_one]

include a

theorem actual_slot (P : Pole L) (e : Effective P) (g : Erasable X i D) :
    ∃ c : FiniteH W.embed (slot W X i P e),
      HasSum (signedLength W.len c) (lambda W * mass P * poly X D (univ.erase i)) := by
  obtain ⟨r,t⟩ := a X i P e
  obtain ⟨c,u⟩ := t (star X i) (star_frozen X i) (star_erasable X i D)
  have price := (slot_sum W (star X i) i P e c).unique u
  rw [star_difference X i h f,star_unit X i h D,mul_one] at price
  rw [price]
  exact t X ⟨rfl,fun _ _ => rfl⟩ g

theorem from_slot : EffectiveLaw W D := by
  intro Y j P p g
  obtain ⟨c,t⟩ := actual_slot Y j h f a P p g
  rw [← (slot_sum W Y j P p c).unique t]
  exact (sums W _).sub (sums W _)

end RimEuler.Cells
