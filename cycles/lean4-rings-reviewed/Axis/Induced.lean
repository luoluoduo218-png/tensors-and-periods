import Axis.Leaves

/-! Deletion with a smaller vertex type in Mathlib is equivalent
to retaining the removed vertices as isolated vertices. -/
set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace RimEuler.Graph
variable {V : Type} [DecidableEq V] {E : Edges V}

variable (E : Edges V) (A : Finset V)

def enter : (asGraph E).induce (A : Set V) →g asGraph (subgraph E A) where
  toFun v := v.val
  map_rel' := by
    intro x y a
    change (asGraph E).Adj x.val y.val at a
    exact ⟨a.1,mem_filter.mpr ⟨a.2,insert_subset x.property (singleton_subset_iff.mpr y.property)⟩⟩

theorem lift {x y : V} (p : (asGraph (subgraph E A)).Walk x y)
    (a : x ∈ A) (b : y ∈ A) :
    ∃ q : ((asGraph E).induce (A : Set V)).Walk ⟨x,a⟩ ⟨y,b⟩, q.map (enter E A) = p := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons x z y h p ih =>
    have c : z ∈ A := (mem_filter.mp h.2).2 (by simp)
    have e : ((asGraph E).induce (A : Set V)).Adj ⟨x,a⟩ ⟨z,c⟩ :=
      show (asGraph E).Adj x z from ⟨h.1,(mem_filter.mp h.2).1⟩
    obtain ⟨q,t⟩ := ih c b
    refine ⟨.cons e q,?_⟩
    rw [Walk.map_cons,t]

theorem deleting : (asGraph (subgraph E A)).IsAcyclic ↔
    ((asGraph E).induce (A : Set V)).IsAcyclic := by
  have j : Function.Injective (enter E A) := fun _ _ h => Subtype.ext h
  constructor
  · intro a x p h
    exact a _ ((Walk.map_isCycle_iff_of_injective j).mpr h)
  · intro a x p h
    have c : x ∈ A := (mem_filter.mp (Walk.adj_snd h.not_nil).2).2 (by simp)
    obtain ⟨q,t⟩ := lift E A p c c
    apply a q
    rw [← Walk.map_isCycle_iff_of_injective j,t]
    exact h

theorem subcriterion [Fintype V] (s : simple E) :
    forest (subgraph E A) ↔ ((asGraph E).induce (A : Set V)).IsAcyclic :=
  (criterion (fun e h => s e (mem_filter.mp h).1)).trans (deleting E A)

end RimEuler.Graph
