import Phase.Exchange

/-! A supported permutation either runs round the entire ring, in one of the
two orientations, or pairs each move with its reverse. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

theorem connected (n : ℕ) : SingleCycle (after n) := by
  intro i j
  have h (k : ℕ) : ((after n)^[k]) i = i + (k : Edge n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [add_assoc]
  exact ⟨(j-i).val, by rw [h]; simp⟩

def Local (σ : Equiv.Perm (Edge n)) :=
  ∀ i, σ i = i ∨ σ i = after n i ∨ σ i = prev n i

theorem inverse_local {σ : Equiv.Perm (Edge n)} (h : Local σ) : Local σ.symm := by
  intro i
  rcases h (σ.symm i) with e|e|e <;> rw [Equiv.apply_symm_apply] at e
  · exact .inl e.symm
  · exact .inr (.inr ((after n).symm_apply_eq.mpr e).symm)
  · exact .inr (.inl ((after n).eq_symm_apply.mp e).symm)

theorem returns {σ : Equiv.Perm (Edge n)} (h : Local σ) (ne : σ ≠ after n)
    {i : Edge n} (a : σ i = after n i) : σ (after n i) = i := by
  by_contra bad
  apply ne
  apply Equiv.ext
  intro j
  obtain ⟨k,rfl⟩ := connected n i j
  have go (m : ℕ) : let v := ((after n)^[m]) i
      σ v = after n v ∧ σ (after n v) ≠ v := by
    induction m with
    | zero => exact ⟨a,bad⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      let v := ((after n)^[m]) i
      constructor
      · rcases h (after n v) with e|e|e
        · exact False.elim (next_ne v (σ.injective (e.trans ih.1.symm)))
        · exact e
        · rw [before_after] at e
          exact False.elim (ih.2 e)
      · intro e
        exact two_ne v (σ.injective (e.trans ih.1.symm))
  exact (go k).1

theorem opposite {σ : Equiv.Perm (Edge n)} (h : Local σ)
    (ne : σ ≠ after n) (np : σ ≠ prev n) (i : Edge n) :
    σ i = after n i ↔ σ (after n i) = i := by
  refine ⟨returns h ne,fun p => ?_⟩
  have r : σ.symm ≠ after n := fun e => np (congrArg Equiv.symm e)
  have a := returns (inverse_local h) r (σ.symm_apply_eq.mpr p.symm)
  exact (σ.symm_apply_eq.mp a).symm

theorem classify {σ : Equiv.Perm (Edge n)} (h : Local σ) (ne : σ ≠ after n)
    (np : σ ≠ prev n) : σ ∈ (matchings (prev n)).image exchange := by
  let S := univ.filter fun i => σ i = after n i
  have hit (i : Edge n) : i ∈ S ↔ σ i = after n i := by
    simp only [S,mem_filter,mem_univ,true_and]
  have previous (i : Edge n) : prev n i ∈ S ↔ σ i = prev n i := by
    rw [hit,opposite h ne np,after_before]
  have hs : S ∈ matchings (prev n) := by
    refine match_iff.mpr fun i a b => ?_
    exact across_ne i (((previous i).mp b).symm.trans ((hit i).mp a))
  refine mem_image.mpr ⟨S,hs,?_⟩
  apply Equiv.ext
  intro i
  simp only [exchange_apply hs,previous,hit]
  split_ifs with a b
  · exact a.symm
  · exact b.symm
  exact ((h i).resolve_right (not_or.mpr ⟨a,b⟩)).symm

theorem decompose (g : Equiv.Perm (Edge n) → ℂ)
    (zero : ∀ σ, ¬Local σ → g σ = 0) :
    ∑ σ, g σ =
      (∑ S ∈ matchings (prev n), g (exchange S)) + g (after n) + g (prev n) := by
  classical
  let s := (matchings (prev n)).image exchange
  have na : after n ∉ s := by
    intro a
    obtain ⟨S,h,e⟩ := mem_image.mp a
    exact (exchange_ne h).1 e
  have np : prev n ∉ insert (after n) s := by
    rw [mem_insert,not_or]
    refine ⟨(rotations_ne n).symm,fun a => ?_⟩
    obtain ⟨S,h,e⟩ := mem_image.mp a
    exact (exchange_ne h).2 e
  have eq : ∑ σ ∈ insert (prev n) (insert (after n) s), g σ = ∑ σ, g σ := by
    refine sum_subset (subset_univ _) (fun σ _ he => zero σ fun h => he ?_)
    by_cases e : σ = prev n
    · exact mem_insert.mpr (Or.inl e)
    by_cases a : σ = after n
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl a)))
    exact mem_insert_of_mem (mem_insert_of_mem (classify h a e))
  rw [← eq,sum_insert np,sum_insert na]
  unfold s
  rw [sum_image (fun _ hs _ ht eq => exchange_inj hs ht eq)]
  ring

end RingPaper.Phase
