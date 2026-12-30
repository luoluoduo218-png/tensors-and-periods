import Axis.Move

/-! All packet, graph and metric identities needed for the pullback
work even at a twist with non-null auxiliary chords. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Background
variable (b : Fin n → Signed G) {D : Spectrum G Ω}

open Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (hb : Null D b) (h : ∑ v, L.archWeight v = 1) (X : Div n L M)

include hb in
theorem on_side (s : Side n) :
    Paper.transform D (side (put b X) s) = Paper.transform D (side X s) := by
  rw [transform_eq,transform_eq]
  rcases s with i|j
  · rfl
  · exact keep_packet b hb X j

include hb in
theorem same_graph : gamma D (put b X) = gamma D X := by
  classical
  simp only [gamma,on_side b hb X]

include hb in
theorem same_price : price D (put b X) = price D X := by
  funext e
  simp only [price,Paper.cost,on_side b hb X]

include hb h in
theorem same_sum (A : Finset (Edge n)) :
    Paper.matching D (put b X) A = Paper.matching D X A := by
  rw [Paper.matching,Paper.matching,same_price b hb,same_graph b hb,adjusted_eq,adjusted_eq,
    keep_width b h]

variable (Q : Raw n (seam G) L)

include hb h in
theorem move_active (H : ActiveForests Q.diagram D) :
    ActiveForests (pull b Q).diagram D := by
  intro m q T
  obtain ⟨a,t⟩ := H q (put b T)
  refine ⟨a,fun Y e g => ?_⟩
  rw [Rebase.measured b (chordCharge b)]
  rw [← same_graph b hb Y] at g
  rw [← same_sum b hb h Y]
  exact t _ (Rebase.put_same b (chordCharge b) q e) g

include hb h in
theorem move_deletion (p : unitLength (pull b Q).diagram = unitLength Q.diagram)
    (H : DeletionRR Q.diagram D) : DeletionRR (pull b Q).diagram D := by
  intro m T i P hp g
  have add : put b (plus T i P) = plus (put b T) i P :=
    Rebase.put_plus b (chordCharge b) T i P
  rw [at_pull,at_pull,add,p,← same_sum b hb h T]
  rw [← same_graph b hb T] at g
  exact H _ _ _ hp g

include hb h in
theorem move_forest (p : unitLength (pull b Q).diagram = unitLength Q.diagram)
    (B : ForestRR Q.diagram D) : ForestRR (pull b Q).diagram D := by
  intro m T g
  rw [at_pull,p,← same_sum b hb h T]
  rw [← same_graph b hb T] at g
  exact B _ g


end Background
end RimEuler
