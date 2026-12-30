import Axis.Graph

/-! A second proof of the vertex-difference identity. Here a graph
is just a set of unordered pairs, with no rim or predecessor. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace RimEuler.Graph

variable {V : Type} [DecidableEq V] {A : Finset V} {E M : Edges V} {i : V}
    {w v : V → ℝ} (a : Finset V → ℝ)

theorem avoid :
    M ∈ matchings (subgraph E (A.erase i)) ↔
    M ∈ matchings (subgraph E A) ∧ i ∉ M.biUnion id := by
  rw [matching_iff,matching_iff]
  constructor
  · rintro ⟨t,p⟩
    refine ⟨⟨fun e he => ?_,p⟩,?_⟩
    · obtain ⟨f,g⟩ := mem_filter.mp (t he)
      exact mem_filter.mpr ⟨f,g.trans (erase_subset _ _)⟩
    · intro h
      obtain ⟨e,he,hi⟩ := mem_biUnion.mp h
      exact (mem_erase.mp ((mem_filter.mp (t he)).2 hi)).1 rfl
  · rintro ⟨⟨t,p⟩,h⟩
    refine ⟨fun e he => ?_,p⟩
    obtain ⟨f,g⟩ := mem_filter.mp (t he)
    exact mem_filter.mpr ⟨f,fun j hj => mem_erase.mpr
      ⟨fun eq => h (mem_biUnion.mpr ⟨e,he,eq ▸ hj⟩),g hj⟩⟩

theorem same_values (h : ∀ j ∈ A, v j = w j) : sum v a A E = sum w a A E := by
  unfold sum
  apply sum_congr rfl
  intro M _
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => h i (mem_sdiff.mp hi).1)

theorem difference (hi : i ∈ A) (h : ∀ j, j ≠ i → v j = w j) :
    sum v a A E - sum w a A E = (v i - w i) * sum w a (A.erase i) E := by
  have select : matchings (subgraph E (A.erase i)) =
      (matchings (subgraph E A)).filter fun M => i ∉ M.biUnion id := by
    ext M
    rw [avoid,mem_filter]
  unfold sum
  rw [← sum_sub_distrib,select,mul_sum,sum_filter]
  apply sum_congr rfl
  intro M _
  let U := A \ M.biUnion id
  have unchanged (j) (hj : j ∈ U.erase i) := h j (mem_erase.mp hj).1
  have eq : (∏ j ∈ U.erase i, v j) = ∏ j ∈ U.erase i, w j :=
    prod_congr rfl unchanged
  rw [← mul_sub]
  split
  · rename_i free
    have u : i ∈ U := mem_sdiff.mpr ⟨hi,free⟩
    have se : A.erase i \ M.biUnion id = U.erase i := by ext; simp [U,and_assoc]
    rw [se,← mul_prod_erase U v u,← mul_prod_erase U w u,eq]
    ring
  · rename_i covered
    have same : (∏ j ∈ U, v j) = ∏ j ∈ U, w j :=
      prod_congr rfl fun j hj => h j fun e => covered (e ▸ (mem_sdiff.mp hj).2)
    rw [same,sub_self,mul_zero]

end RimEuler.Graph
