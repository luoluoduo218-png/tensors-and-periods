import Axis.Forest

/-! Volume I, L9188–9205. Edges are distinct undirected pairs by
edge_inj and simple. Matchings are pairwise disjoint, and vertex
weights are read from the original divisor even on a subgraph. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

def choices (E : Finset (Edge n)) : Finset (Finset (Edge n)) :=
  E.powerset.filter fun M =>
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

def vertices (M : Finset (Edge n)) := M.biUnion ends

def piece (w a : Edge n → ℝ) (A M : Finset (Edge n)) : ℝ :=
  (∏ e ∈ M, -a e) * ∏ i ∈ A \ vertices M, w i

def polynomial (w a : Edge n → ℝ) (A E : Finset (Edge n)) : ℝ :=
  ∑ M ∈ choices (induced A E), piece w a A M

variable {M E A : Finset (Edge n)} {i : Edge n}

theorem used : i ∈ vertices M ↔ i ∈ M ∨ prev n i ∈ M := by
  simp only [vertices,mem_biUnion,incident_iff]
  constructor
  · rintro ⟨e,h,rfl|rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩

theorem choice_iff :
    M ∈ choices E ↔ M ∈ matchings (prev n) ∧ M ⊆ E := by
  simp only [choices,mem_filter,mem_powerset,matchings,mem_univ,true_and]
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨fun e he hf => ?_,sub⟩
    exact disjoint_left.mp (h e he (prev n e) hf (previous_ne e).symm)
      ((incident_iff _ _).mpr (.inl rfl)) ((incident_iff _ _).mpr (.inr rfl))
  · rintro ⟨h,sub⟩
    refine ⟨sub,fun e he f hf ne => disjoint_left.mpr ?_⟩
    intro v hv hw
    rcases (incident_iff _ _).mp hv with p | p <;>
      rcases (incident_iff _ _).mp hw with q | q
    · exact ne (p.trans q.symm)
    · exact h v (p ▸ he) (q ▸ hf)
    · exact h v (q ▸ hf) (p ▸ he)
    · exact ne (p.trans q.symm)

theorem choice_erase :
    M ∈ choices (induced (A.erase i) E) ↔
      M ∈ choices (induced A E) ∧ i ∉ vertices M := by
  rw [choice_iff,choice_iff,vertices]
  simp only [mem_biUnion,Finset.subset_iff,induced_erase]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨⟨h,fun _ he => (t he).1⟩,fun ⟨_,he,u⟩ => (t he).2 u⟩
  · rintro ⟨⟨h,t⟩,u⟩
    exact ⟨h,fun e he => ⟨t he,fun v => u ⟨e,he,v⟩⟩⟩

theorem empty_graph {w a : Edge n → ℝ} (empty : induced A E = ∅) :
    polynomial w a A E = ∏ i ∈ A, w i := by
  have only : choices (∅ : Finset (Edge n)) = {∅} := by
    ext M
    simp [choice_iff,matchings]
    rintro rfl
    simp
  simp [polynomial,empty,only,piece,vertices]


end RimEuler
