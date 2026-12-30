import ATG.Matching

/-! A direct quantitative version of the bounded polynomial argument in
§3. It needs no differentiation or spectral result. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle
namespace Quantitative
variable {I : Type} {A δ : ℝ}

theorem product_difference (s : Finset I) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (f g : I → ℝ) (hf : ∀ i, |f i| ≤ A) (hg : ∀ i, |g i| ≤ A)
    (h : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * A^s.card * δ := by
  classical
  have ha : 0 ≤ A := zero_le_one.trans hA
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have p : |∏ j ∈ s, g j| ≤ A^s.card := by
      rw [abs_prod,← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hg j)
    rw [prod_insert hi,prod_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    refine (abs_sub_le _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) ha)
      (mul_le_mul (h i) p (abs_nonneg _) hδ)).trans ?_
    have le : δ * A^s.card ≤ δ * A^s.card * A :=
      le_mul_of_one_le_right (mul_nonneg hδ (pow_nonneg ha _)) hA
    linarith only [le]

variable [Fintype I] [DecidableEq I]

def sensitivity (p : Equiv.Perm I) (A : ℝ) :=
  ((matchings p).card : ℝ) * Fintype.card I * A ^ (Fintype.card I)

def item (p : Equiv.Perm I) (w E : I → ℝ) (M : Finset I) (i : I) :=
  if i ∈ M then -E i else if p i ∈ M then 1 else w i

omit [Fintype I] in
theorem item_le (p : Equiv.Perm I) (hA : 1 ≤ A) {w E : I → ℝ}
    (hw : ∀ i, |w i| ≤ A) (hE : ∀ i, |E i| ≤ A) (M : Finset I) (i : I) :
    |item p w E M i| ≤ A := by
  unfold item
  split
  · rw [abs_neg]
    exact hE i
  split
  · simpa only [abs_one] using hA
  exact hw i

omit [Fintype I] in
theorem item_delta (p : Equiv.Perm I) (hδ : 0 ≤ δ) {w w' E E' : I → ℝ}
    (hw : ∀ i, |w i - w' i| ≤ δ) (hE : ∀ i, |E i - E' i| ≤ δ) (M : Finset I) (i : I) :
    |item p w E M i - item p w' E' M i| ≤ δ := by
  unfold item
  split
  · rw [neg_sub_neg,abs_sub_comm]
    exact hE i
  split
  · simpa only [sub_self,abs_zero] using hδ
  exact hw i

theorem matching_bound (p : Equiv.Perm I) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    {w w' E E' : I → ℝ}
    (hw : ∀ i, |w i| ≤ A) (hf : ∀ i, |E i| ≤ A)
    (hw' : ∀ i, |w' i| ≤ A) (hf' : ∀ i, |E' i| ≤ A)
    (dw : ∀ i, |w i - w' i| ≤ δ) (df : ∀ i, |E i - E' i| ≤ δ) :
    |model p w 0 0 (fun i _ => E i) (fun _ => false) -
      model p w' 0 0 (fun i _ => E' i) (fun _ => false)| ≤ sensitivity p A * δ := by
  unfold model
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have sub (M : Finset I) (_ : M ∈ matchings p) :
      |term p w 0 0 (fun i _ => E i) M (fun _ => false) -
        term p w' 0 0 (fun i _ => E' i) M (fun _ => false)| ≤
          (Fintype.card I : ℝ) * A^(Fintype.card I) * δ := by
    simpa only [card_univ,term,item,Bool.false_eq_true,if_false,add_zero] using
      product_difference univ hA hδ _ _ (item_le p hA hw hf M)
        (item_le p hA hw' hf' M) (item_delta p hδ dw df M)
  refine (sum_le_card_nsmul _ _ _ sub).trans_eq ?_
  rw [nsmul_eq_mul,sensitivity]
  ring

end Quantitative
