import Axis.Operations

/-! Signed increments on the full graph and arbitrary changes of
unary parts on a set whose individual vertices break every cycle.
This file assumes only the effective printed deletion rule. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (d : DeletionRR S D) (X : Div n L M) (b : Outside n G)

def defect (S : System n L) (D : Spectrum G Ω) (X : Div n L M) (b : Outside n G) :=
  atAll S X b - normalization S * matching D X b univ

include d

theorem signed (i : Edge n) (P : L.At M → ℝ)
    (g : Graph.forest (Graph.subgraph (gamma D X b) (univ.erase i))) :
    atAll S (Paper.plus X i P) b - atAll S X b =
      normalization S * Paper.mass L M P * matching D X b (univ.erase i) := by
  have a := d X b i (fun v => max (P v) 0) (fun _ => le_max_right _ _) g
  have t := d (Paper.plus X i P) b i (fun v => max (-(P v)) 0) (fun _ => le_max_right _ _) g
  rw [Paper.join_split] at a
  rw [match_plus] at t
  rw [← Paper.split_mass P]
  linear_combination a - t

theorem independent {Y : Div n L M} (r : X.rim = Y.rim) (t : X.chord = Y.chord)
    (g : ∀ i, X.unary i ≠ Y.unary i →
      Graph.forest (Graph.subgraph (gamma D X b) (univ.erase i))) :
    defect S D Y b = defect S D X b := by
  let partialTwist (U : Finset (Edge n)) : Div n L M :=
    ⟨fun j => if j ∈ U then Y.unary j else X.unary j,X.rim,X.chord⟩
  have step (U : Finset (Edge n)) : defect S D (partialTwist U) b = defect S D X b := by
    induction U using Finset.induction_on with
    | empty =>
      have eq : partialTwist ∅ = X :=
        twist_ext (fun _ _ => by simp [partialTwist]) (fun _ => rfl) (fun _ => rfl)
      rw [eq]
    | @insert i U hi ih =>
      by_cases same : X.unary i = Y.unary i
      · have eq : partialTwist (insert i U) = partialTwist U := by
          refine twist_ext (fun j _ => ?_) (fun _ => rfl) (fun _ => rfl)
          by_cases e : j = i
          · simp [partialTwist,e,same]
          · simp [partialTwist,e]
        rwa [eq]
      let P := fun v => Y.unary i v - X.unary i v
      have e : partialTwist (insert i U) = Paper.plus (partialTwist U) i P := by
        refine twist_ext (fun j v => ?_) (fun _ => rfl) (fun _ => rfl)
        by_cases a : j = i
        · simp [partialTwist,Paper.plus,P,a,hi]
        · simp [partialTwist,Paper.plus,a]
      rw [e,← ih]
      have a := signed d (partialTwist U) b i P (g i same)
      rw [mul_assoc,← match_delta] at a
      unfold defect
      linarith
  have full : partialTwist univ = Y :=
    twist_ext (fun _ _ => by simp [partialTwist]) (congrFun r) (congrFun t)
  rw [← full]
  exact step univ

end AllPairs
end RimEuler
