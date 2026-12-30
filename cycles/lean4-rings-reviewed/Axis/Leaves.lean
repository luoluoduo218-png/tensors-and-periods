import Axis.Acyclic

/-! Converse. Without a leaf, a nonempty finite acyclic subgraph
would give simple paths longer than the number of vertices. -/
set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace RimEuler.Graph
variable {V : Type} [DecidableEq V] {E : Edges V}

theorem along_path {G : SimpleGraph V} (a : G.IsAcyclic)
    {x y z : V} {p : G.Walk x y} (b : p.IsPath)
    (c : G.Adj x z) (d : z ∈ p.support) : z = p.snd := by
  have e : c.toWalk = p.takeUntil z d :=
    congrArg Subtype.val (a.path_unique ⟨_,Walk.IsPath.of_adj c⟩ ⟨_,b.takeUntil d⟩)
  exact (congrArg Walk.snd e).trans (p.snd_takeUntil c.ne.symm d)

theorem incident {U : Edges V} (h : simple U) {x : V}
    {e : Finset V} (he : e ∈ U) (hx : x ∈ e) : ∃ y, (asGraph U).Adj x y ∧ e = {x,y} := by
  obtain ⟨v,w,d,rfl⟩ := card_eq_two.mp (h e he)
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨w,⟨d,he⟩,rfl⟩
  · exact ⟨v,⟨d.symm,by rwa [pair_comm]⟩,pair_comm _ _⟩

theorem leaf [Fintype V] (h : simple E) (a : (asGraph E).IsAcyclic) (u : E.Nonempty) :
    ∃ v, ∃! e, e ∈ E ∧ v ∈ e := by
  by_contra no
  have more {v w} (k : (asGraph E).Adj v w) : ∃ z, (asGraph E).Adj v z ∧ z ≠ w := by
    by_contra stop
    refine no ⟨v,{v,w},⟨k.2,by simp⟩,?_⟩
    intro s t
    obtain ⟨z,hz,rfl⟩ := incident h t.1 t.2
    have e : z = w := by_contra fun d => stop ⟨z,hz,d⟩
    rw [e]
  have long (m : ℕ) : ∃ x y, ∃ p : (asGraph E).Walk x y, p.IsPath ∧ m < p.length := by
    induction m with
    | zero =>
      obtain ⟨e,t⟩ := u
      obtain ⟨v,w,r,rfl⟩ := card_eq_two.mp (h e t)
      have k : (asGraph E).Adj v w := ⟨r,t⟩
      exact ⟨v,w,k.toWalk,Walk.IsPath.of_adj k,by exact Nat.zero_lt_one⟩
    | succ m ih =>
      obtain ⟨v,w,p,hp,len⟩ := ih
      have k := Walk.adj_snd (p:=p) (Walk.not_nil_iff_lt_length.mpr (by omega))
      obtain ⟨z,l,d⟩ := more k
      exact ⟨z,w,Walk.cons l.symm p,(Walk.cons_isPath_iff _ _).mpr
        ⟨hp,fun m => d (along_path a hp l m)⟩,by rw [Walk.length_cons]; omega⟩
  obtain ⟨_,_,p,hp,r⟩ := long (Fintype.card V)
  have f := hp.support_nodup.length_le_card
  rw [Walk.length_support] at f
  omega

theorem criterion [Fintype V] (h : simple E) : forest E ↔ (asGraph E).IsAcyclic := by
  refine ⟨leaf_acyclic,fun a => ⟨h,?_⟩⟩
  intro U su u
  have le : asGraph U ≤ asGraph E := fun _ _ d => ⟨d.1,su d.2⟩
  exact leaf (fun e he => h e (su he)) (fun _ p b =>
    a (Walk.mapLe le p) ((Walk.mapLe_isCycle le).mpr b)) u

end RimEuler.Graph
