import Axis.Reference
import Axis.Compare

/-! Keep the exterior profiles throughout a single cut, even if
all pairs meeting that axis have nonzero packet. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (D : Spectrum G Ω) (X : Div n L M) (b : Outside n G)
    (i : Edge n) (P : L.At M → ℝ)

omit [MeasurableSingletonClass G] in
theorem graph_simple : Graph.simple (gamma D X b) := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  exact card_pair (forward e).ne

theorem plus_width (j : Edge n) :
    adjusted (Paper.plus X i P) b j =
      adjusted X b j + if j = i then Paper.mass L M P else 0 := by
  rw [widths_eq,widths_eq,full,full,Paper.width_plus]
  ring

theorem match_plus :
    matching D (Paper.plus X i P) b (univ.erase i) = matching D X b (univ.erase i) := by
  apply Graph.same_values
  intro j hj
  simp [plus_width,(mem_erase.mp hj).1]

theorem match_delta :
    matching D (Paper.plus X i P) b univ - matching D X b univ =
      Paper.mass L M P * matching D X b (univ.erase i) := by
  have a := Graph.difference (price D X b) (E:=gamma D X b)
    (v:=adjusted (Paper.plus X i P) b) (w:=adjusted X b) (mem_univ i)
    (fun j hj => by simp [plus_width,hj])
  rw [plus_width,if_pos rfl,add_sub_cancel_left] at a
  exact a

variable (p : Pin n L M)

omit [MeasurableSingletonClass G] in
theorem cut_graph : gamma D (p.lower X) b = gamma D X b := by
  change gamma D (Paper.plus (p.lower X) p.axis p.pole) b = gamma D X b
  rw [Paper.restore]

theorem cut_value :
    matching D X b univ - matching D (p.lower X) b univ =
      p.mass * matching D X b (univ.erase p.axis) := by
  have a := match_delta D (p.lower X) b p.axis p.pole
  have z := match_plus D (p.lower X) b p.axis p.pole
  rw [Paper.restore] at a z
  rw [z]
  exact a

end AllPairs
end RimEuler
