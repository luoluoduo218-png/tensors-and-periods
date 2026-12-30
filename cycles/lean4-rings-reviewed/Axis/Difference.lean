import Axis.Polynomial

/-! Unary differences of the *matching polynomial*, including the
case w i = 0. Only the terms in which i is uncovered survive. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

variable {w w' : Edge n → ℝ} {A : Finset (Edge n)} {i : Edge n}
    (a : Edge n → ℝ) (E : Finset (Edge n))

theorem congr_weight (h : ∀ j ∈ A, w' j = w j) :
    polynomial w' a A E = polynomial w a A E := by
  apply sum_congr rfl
  intro M _
  unfold piece
  rw [prod_congr (s₁:=A \ vertices M) (s₂:=A \ vertices M) (f:=w') (g:=w) rfl
    (fun j hj => h j (mem_sdiff.mp hj).1)]

theorem piece_change (M : Finset (Edge n)) (hi : i ∈ A)
    (h : ∀ j, j ≠ i → w' j = w j) :
    piece w' a A M - piece w a A M =
      if i ∉ vertices M then (w' i - w i) * piece w a (A.erase i) M else 0 := by
  unfold piece
  split
  · rename_i free
    have mem : i ∈ A \ vertices M := mem_sdiff.mpr ⟨hi,free⟩
    have eq : (A \ vertices M).erase i = A.erase i \ vertices M := by
      ext j
      simp only [mem_erase,mem_sdiff,and_assoc]
    have keep : (∏ j ∈ A.erase i \ vertices M, w' j) = ∏ j ∈ A.erase i \ vertices M, w j :=
      prod_congr rfl fun j hj => h j (mem_erase.mp (mem_sdiff.mp hj).1).1
    rw [← mul_prod_erase _ w' mem,← mul_prod_erase _ w mem,eq,keep]
    ring
  · rename_i touched
    have keep : (∏ j ∈ A \ vertices M, w' j) = ∏ j ∈ A \ vertices M, w j :=
      prod_congr rfl fun j hj => h j fun e => touched (e ▸ (mem_sdiff.mp hj).2)
    rw [keep,sub_self]

theorem poly_change (hi : i ∈ A) (h : ∀ j, j ≠ i → w' j = w j) :
    polynomial w' a A E - polynomial w a A E =
      (w' i - w i) * polynomial w a (A.erase i) E := by
  classical
  have eq : choices (induced (A.erase i) E) =
      (choices (induced A E)).filter fun M => i ∉ vertices M := by
    ext M
    rw [choice_erase,mem_filter]
  unfold polynomial
  rw [← sum_sub_distrib,eq,mul_sum,sum_filter]
  exact sum_congr rfl fun M _ => piece_change a M hi h


end RimEuler
