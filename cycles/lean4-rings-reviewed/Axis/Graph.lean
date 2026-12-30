import Axis.Polynomial

/-! An independent statement of the book's graph operations.
V can be any finite vertex set. An edge is its unordered pair of
endpoints. No cyclic numbering, packet map or Euler data occurs. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

namespace Graph

variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Finset (Finset V)

def simple (E : Edges V) := ∀ e ∈ E, e.card = 2

def forest (E : Edges V) : Prop :=
  simple E ∧ ∀ U ⊆ E, U.Nonempty → ∃ v : V, ∃! e, e ∈ U ∧ v ∈ e

def subgraph (E : Edges V) (A : Finset V) := E.filter fun e => e ⊆ A

def matchings (E : Edges V) :=
  E.powerset.filter fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem matching_iff {E M : Edges V} : M ∈ matchings E ↔
    M ⊆ E ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
  simp only [matchings,mem_filter,mem_powerset]

def sum (w : V → ℝ) (a : Finset V → ℝ) (A : Finset V) (E : Edges V) :=
  ∑ M ∈ matchings (subgraph E A), (∏ e ∈ M, -a e) * ∏ i ∈ A \ M.biUnion id, w i

theorem subgraph_labels (A E : Finset (Edge n)) :
    subgraph (E.image ends) A = (induced A E).image ends := filter_image

theorem as_pairs (E : Finset (Edge n)) :
    forest (E.image ends) ↔ RimEuler.Forest E := by
  constructor
  · rintro ⟨_,h⟩ U sub ne
    obtain ⟨v,M,⟨mem,hv⟩,uniq⟩ := h _ (image_subset_image sub) (ne.image ends)
    obtain ⟨e,he,rfl⟩ := mem_image.mp mem
    exact ⟨v,e,he,hv,fun f hf hfv => edge_inj (uniq _ ⟨mem_image_of_mem _ hf,hfv⟩)⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact RimEuler.simple e
    · intro U sub ne
      obtain ⟨T,t,rfl⟩ := subset_image_iff.mp sub
      obtain ⟨v,e,he,hv,uniq⟩ := h T t (image_nonempty.mp ne)
      refine ⟨v,ends e,⟨mem_image_of_mem _ he,hv⟩,?_⟩
      rintro z ⟨hz,hzv⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      exact congrArg ends (uniq b hb hzv)

theorem pair_choices (E : Finset (Edge n)) :
    matchings (E.image ends) = (choices E).image (Finset.image ends) := by
  ext M
  constructor
  · intro h
    obtain ⟨s,d⟩ := matching_iff.mp h
    obtain ⟨T,t,rfl⟩ := subset_image_iff.mp s
    refine mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr t,?_⟩,rfl⟩
    exact fun e he f hf ne =>
      d _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf) (fun eq => ne (edge_inj eq))
  · intro h
    obtain ⟨T,t,rfl⟩ := mem_image.mp h
    obtain ⟨s,d⟩ := mem_filter.mp t
    refine matching_iff.mpr ⟨image_subset_image (mem_powerset.mp s),?_⟩
    intro e he f hf ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact d u hu v hv (mt (congrArg ends) ne)

theorem pair_sum (w : Edge n → ℝ) (a : Finset (Edge n) → ℝ) (A E : Finset (Edge n)) :
    sum w a A (E.image ends) = polynomial w (fun e => a (ends e)) A E := by
  rw [sum,subgraph_labels,pair_choices,sum_image (image_injective edge_inj).injOn]
  unfold polynomial
  refine sum_congr rfl fun M _ => ?_
  rw [prod_image edge_inj.injOn,image_biUnion]
  rfl

end Graph

end RimEuler
