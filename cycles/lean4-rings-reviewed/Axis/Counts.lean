import Axis.Coverage

/-! Bijection with all two-element subsets and unbounded counts. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

open SlotBridge
namespace AllPairs

theorem exact_pairs :
    (univ : Finset (Label n)).image key = powersetCard 2 (univ : Finset (Edge n)) := by
  ext S
  rw [mem_powersetCard]
  constructor
  · intro h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact ⟨subset_univ _,card_pair (forward e).ne⟩
  · rintro ⟨_,t⟩
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp t
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨e,r,_⟩ := covers h
      exact mem_image.mpr ⟨e,mem_univ _,by rw [key,r]⟩
    · obtain ⟨e,r,_⟩ := covers h
      exact mem_image.mpr ⟨e,mem_univ _,by rw [key,r]; exact pair_comm _ _⟩

theorem count_labels (n : ℕ) : Fintype.card (Label n) = (n+3).choose 2 := by
  have a := congrArg Finset.card (exact_pairs (n:=n))
  rw [card_image_of_injective _ key_injective,card_powersetCard,card_univ,card_univ,
    Fintype.card_fin] at a
  exact a

theorem count_extra (n : ℕ) : Fintype.card (Extra n) = n*(n+1)/2 := by
  have a := count_labels n
  rw [Nat.choose_two_right] at a
  simp only [Label,Side,Edge,Fintype.card_sum,Fintype.card_fin] at a
  rw [show n+3-1 = n+2 by omega,
    show (n+3)*(n+2) = n*(n+1) + 2*(n+3+n) by ring] at a
  omega

theorem first_missing :
    Fintype.card (Extra 0) = 0 ∧ Fintype.card (Extra 1) = 1 ∧
    Fintype.card (Extra 2) = 3 ∧ Fintype.card (Extra 3) = 6 := by
  norm_num [count_extra]

theorem square_pair : ∃ e : Extra 1, e.val = (1,3) ∧
    ∀ s : Side 1, ordered (.inl s) ≠ e.val :=
  ⟨⟨(1,3),by decide⟩,rfl,fun s => extra_ne s _⟩


end AllPairs
end RimEuler
