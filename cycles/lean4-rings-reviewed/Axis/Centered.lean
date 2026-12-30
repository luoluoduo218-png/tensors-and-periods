import Axis.Graph

/-! Two combinatorial facts used to recover the price of a single
cut in a graph with arbitrary pairs, with no cyclic order. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}


namespace Graph
variable {V : Type} [DecidableEq V] {E : Edges V} {i : V}

theorem centered (g : simple E) (h : ∀ e ∈ E, i ∈ e) : forest E := by
  refine ⟨g,?_⟩
  intro U sub ne
  obtain ⟨e,he⟩ := ne
  have c := g e (sub he)
  have t := h e (sub he)
  obtain ⟨v,hv⟩ : (e.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem t,c]
    decide
  obtain ⟨d,w⟩ := mem_erase.mp hv
  have eq (f) (hf : f ∈ U) (z : v ∈ f) : {v,i} = f :=
    eq_of_subset_of_card_le (insert_subset z (singleton_subset_iff.mpr (h f (sub hf))))
      (by rw [g f (sub hf),card_pair d])
  exact ⟨v,e,⟨he,w⟩,fun f hf => (eq f hf.1 hf.2).symm.trans (eq e he w)⟩

theorem erase_center [Fintype V] (h : ∀ e ∈ E, i ∈ e) :
    subgraph E (univ.erase i) = ∅ := by
  ext e
  simp
  intro t
  obtain ⟨he,sub⟩ := mem_filter.mp t
  exact (mem_erase.mp (sub (h e he))).1 rfl

theorem no_edges {A : Finset V} (h : subgraph E A = ∅) (w : V → ℝ)
    (a : Finset V → ℝ) : sum w a A E = ∏ j ∈ A, w j := by
  have only : matchings (∅ : Edges V) = {∅} := by
    ext M
    simp [matching_iff]
    rintro rfl
    simp
  simp [sum,h,only]

end Graph
end RimEuler
