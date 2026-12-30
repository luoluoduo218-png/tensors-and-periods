import Trace.Labels
import Axis.Induced

/-! Functoriality of the matching polynomial under a bijection, including
the deletion of an axis. No packet or Euler hypotheses are used here. -/
set_option autoImplicit false
noncomputable section
open Finset SimpleGraph RimEuler.Graph
namespace RingPaper.Renumber

variable {V : Type} [DecidableEq V] (σ : Equiv.Perm V)

theorem subgraph_image (E : Edges V) (A : Finset V) :
    subgraph (E.image (image σ)) (A.image σ) = (subgraph E A).image (image σ) := by
  simp only [subgraph,filter_image,image_subset_image_iff σ.injective]

theorem disjoint_image (e f : Finset V) :
    Disjoint (e.image σ) (f.image σ) ↔ Disjoint e f := by
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · exact fun h _ he hf => h (mem_image_of_mem σ he) (mem_image_of_mem σ hf)
  · intro h y ey fy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ey
    obtain ⟨b,hb,k⟩ := mem_image.mp fy
    exact h ha (σ.injective k ▸ hb)

theorem matching_image (E M : Edges V) :
    M.image (image σ) ∈ matchings (E.image (image σ)) ↔ M ∈ matchings E := by
  have inj := image_injective σ.injective
  rw [matching_iff,matching_iff,image_subset_image_iff inj]
  apply and_congr_right
  intro _
  constructor
  · intro h e he f hf ne
    exact (disjoint_image σ e f).mp
      (h _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf) (inj.ne ne))
  · intro h e he f hf ne
    obtain ⟨e,h₁,rfl⟩ := mem_image.mp he
    obtain ⟨f,h₂,rfl⟩ := mem_image.mp hf
    exact (disjoint_image σ e f).mpr (h _ h₁ _ h₂ fun t => ne (congrArg _ t))

theorem matchings_image (E : Edges V) :
    matchings (E.image (image σ)) = (matchings E).image (image (image σ)) := by
  ext M
  constructor
  · intro h
    obtain ⟨N,_,rfl⟩ := subset_image_iff.mp (matching_iff.mp h).1
    exact mem_image.mpr ⟨N,(matching_image σ E N).mp h,rfl⟩
  · intro h
    obtain ⟨N,u,rfl⟩ := mem_image.mp h
    exact (matching_image σ E N).mpr u

theorem free_image (M : Edges V) (A : Finset V) :
    A.image σ \ (M.image (image σ)).biUnion id = (A \ M.biUnion id).image σ := by
  rw [image_sdiff _ _ σ.injective,biUnion_image,image_biUnion]
  rfl

theorem sum_image_graph (w : V → ℝ) (a : Finset V → ℝ) (E : Edges V) (A : Finset V) :
    RimEuler.Graph.sum w a (A.image σ) (E.image (image σ)) =
    RimEuler.Graph.sum (w ∘ σ) (a ∘ image σ) A E := by
  have inj := image_injective σ.injective
  rw [RimEuler.Graph.sum,RimEuler.Graph.sum,subgraph_image,matchings_image,
    sum_image (image_injective inj).injOn]
  apply sum_congr rfl
  intro M _
  rw [free_image,prod_image inj.injOn,prod_image σ.injective.injOn]
  rfl

theorem acyclic_to_image (E : Edges V) (h : (asGraph E).IsAcyclic) :
    (asGraph (E.image (image σ))).IsAcyclic := by
  let f : asGraph (E.image (image σ)) →g asGraph E :=
    { toFun := σ.symm
      map_rel' := by
        intro u v e
        refine ⟨σ.symm.injective.ne e.1,?_⟩
        obtain ⟨s,t,hs⟩ := mem_image.mp e.2
        have k : s = {σ.symm u,σ.symm v} := by
          apply image_injective σ.injective
          simp [hs]
        exact k ▸ t }
  have inj : Function.Injective f := σ.symm.injective
  intro x p c
  exact h _ ((Walk.map_isCycle_iff_of_injective inj).mpr c)

theorem unimage (E : Edges V) :
    (E.image (image σ)).image (image σ.symm) = E := by
  rw [image_image]
  have e : image σ.symm ∘ image σ = @id (Finset V) := by
    funext p
    simp [Function.comp_def,image_image]
  rw [e,image_id]

end RingPaper.Renumber
