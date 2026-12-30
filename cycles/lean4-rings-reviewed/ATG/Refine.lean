import ATG.Guards

/-! Build the actual binary subdivision, with a separately translated left
endpoint in every child. No bound on any difference is assumed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
namespace ATG.Cycle.Fine
variable {I S : Type} [Fintype I] [DecidableEq I] [AddCommGroup S]

def LinearAt (f : (I → S) → ℝ) (i : I) : Prop :=
  ∀ (d : I → S) (a b : S), f (Function.update d i (a+b)) =
    f (Function.update d i a) + f (Function.update d i b)

theorem prodLinear (u : I → S → ℝ) (i : I)
    (h : ∀ x y, u i (x+y) = u i x + u i y) :
    LinearAt (fun d => ∏ j, u j (d j)) i := by
  intro d x y
  have id (s : S) : (∏ j, u j (Function.update d i s j)) =
      u i s * ∏ j ∈ univ.erase i, u j (d j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  dsimp only
  rw [id, id, id, h, add_mul]

variable {p : Equiv.Perm I} {F C W : (I → S) → ℝ} {δ : ℝ}

theorem oneAxis (i : I) (hc : LinearAt C i) (hw : LinearAt W i)
    (d : I → S) (parts : List S) (hne : parts ≠ [])
    (h : ∀ a ∈ parts, ∀ x,
      Division p F δ x (Function.update d i a)
        (C (Function.update d i a)) (W (Function.update d i a))) (x : I → S) :
    Division p F δ x (Function.update d i parts.sum)
      (C (Function.update d i parts.sum)) (W (Function.update d i parts.sum)) := by
  induction parts generalizing x with
  | nil => contradiction
  | cons a t ih =>
    by_cases he : t = []
    · subst t; simpa using h a (by simp) x
    rw [List.sum_cons,hc,hw]
    apply Division.join i a
    · rw [Function.update_idem]
      exact h a (by simp) x
    · rw [Function.update_self, add_sub_cancel_left,Function.update_idem]
      exact ih he (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

/-- Nonempty lists include the one-element list [0] for a zero edge. -/
theorem refineAll (s : Finset I) (ok : I → S → Prop)
    (hc : ∀ i ∈ s, LinearAt C i) (hw : ∀ i ∈ s, LinearAt W i)
    (d : I → S)
    (parts : ∀ i ∈ s, ∃ l : List S, l ≠ [] ∧ l.sum = d i ∧ ∀ a ∈ l, ok i a)
    (leaf : ∀ (v : I → S), (∀ i ∈ s, ok i (v i)) → (∀ i ∉ s, v i = d i) →
      ∀ x, Division p F δ x v (C v) (W v)) (x : I → S) :
    Division p F δ x d (C d) (W d) := by
  induction s using Finset.induction_on generalizing d x with
  | empty => exact leaf d (by simp) (by simp) x
  | @insert i s hi ih =>
    obtain ⟨l,hne,hl,hok⟩ := parts i (by simp)
    have each (a : S) (ha : a ∈ l) (x : I → S) :
        Division p F δ x (Function.update d i a)
          (C (Function.update d i a)) (W (Function.update d i a)) := by
      apply ih (fun j hj => hc j (mem_insert_of_mem hj))
        (fun j hj => hw j (mem_insert_of_mem hj))
      · intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hji]
        exact parts j (mem_insert_of_mem hj)
      · intro v good fix
        apply leaf v
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · rw [fix _ hi,Function.update_self]; exact hok _ ha
          exact good j hj
        · intro j hj
          simp only [mem_insert,not_or] at hj
          rw [fix _ hj.2,Function.update_of_ne hj.1]
    simpa only [hl,Function.update_eq_self] using
      oneAxis i (hc i (by simp)) (hw i (by simp)) d l hne each x

end ATG.Cycle.Fine
