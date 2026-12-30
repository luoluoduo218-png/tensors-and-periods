import Axis.Graph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The finite leaf formulation implies Mathlib acyclicity.
A simple cycle would give each of its vertices two neighbours
in the subgraph on its support. -/
set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace RimEuler.Graph
variable {V : Type} [DecidableEq V] {E : Edges V}

def asGraph (E : Edges V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ {i,j} ∈ E
  symm := fun i j h => ⟨Ne.symm h.1,by rw [pair_comm]; exact h.2⟩
  loopless := fun _ h => h.1 rfl

theorem linked (x y : V) : (asGraph E).Adj x y ↔ x ≠ y ∧ {x,y} ∈ E := Iff.rfl

theorem leaf_acyclic (h : forest E) : (asGraph E).IsAcyclic := by
  intro x c a
  let U := subgraph E c.support.toFinset
  have inside {v w} (p : v ∈ c.support) (q : w ∈ c.support)
      (l : (asGraph E).Adj v w) : ({v,w} : Finset V) ∈ U :=
    mem_filter.mpr ⟨l.2,insert_subset (List.mem_toFinset.mpr p)
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr q))⟩
  have u : U.Nonempty :=
    ⟨_,inside c.start_mem_support (c.getVert_mem_support 1) (Walk.adj_snd a.not_nil)⟩
  obtain ⟨v,e,⟨he,hv⟩,uniq⟩ := h.2 U (filter_subset _ _) u
  have p := List.mem_toFinset.mp ((mem_filter.mp he).2 hv)
  let d := c.rotate p
  have r : d.IsCycle := a.rotate p
  have subset {w} (m : w ∈ d.support) : w ∈ c.support := by
    rcases d.mem_support_iff.mp m with t|t
    · exact t.symm ▸ p
    · exact c.mem_support_iff.mpr (.inr ((c.support_rotate p).mem_iff.mp t))
  have k := Walk.adj_snd r.not_nil
  have l := (Walk.adj_penultimate r.not_nil).symm
  have f := uniq {v,d.snd} ⟨inside p (subset (d.getVert_mem_support 1)) k,by simp⟩
  have g := uniq {v,d.penultimate}
    ⟨inside p (subset (d.getVert_mem_support (d.length-1))) l,by simp⟩
  have m : d.snd ∈ ({v,d.penultimate} : Finset V) := by rw [g,← f]; simp
  exact r.snd_ne_penultimate (mem_singleton.mp ((mem_insert.mp m).resolve_left k.ne.symm))

end RimEuler.Graph
