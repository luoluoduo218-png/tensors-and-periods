import Axis.Incidence
import Mathlib.GroupTheory.Perm.Fin

/-! The matchings in the cycle polynomial give products of disjoint
transpositions. Keep the two full rotations separate even for length three. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

theorem before_after (i : Edge n) : prev n (after n i) = i := (after n).symm_apply_apply i

theorem after_before (i : Edge n) : after n (prev n i) = i := (after n).apply_symm_apply i

theorem across_ne (i : Edge n) : prev n i ≠ after n i := by
  intro h
  exact two_ne i (by rw [← h, after_before])

theorem rotations_ne (n : ℕ) : after n ≠ prev n := by
  intro e
  exact across_ne (0 : Edge n) (congrArg (fun f : Equiv.Perm (Edge n) => f 0) e.symm)

theorem match_iff {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}
    {p : Equiv.Perm I} : S ∈ matchings p ↔ ∀ i ∈ S, p i ∉ S := by
  simp only [matchings,mem_filter,mem_univ,true_and]

theorem match_prev {S : Finset (Edge n)} (h : S ∈ matchings (prev n))
    {i : Edge n} (p : i ∈ S) : prev n i ∉ S := match_iff.mp h i p

theorem match_next {S : Finset (Edge n)} (h : S ∈ matchings (prev n))
    {i : Edge n} (p : i ∈ S) : after n i ∉ S := by
  intro q
  exact match_prev h q (by rwa [before_after])

def move (S : Finset (Edge n)) (i : Edge n) : Edge n :=
  if i ∈ S then after n i else if prev n i ∈ S then prev n i else i

theorem move_involutive {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) :
    Function.Involutive (move S) := by
  intro i
  by_cases a : i ∈ S
  · unfold move
    rw [if_pos a,if_neg (match_next h a),before_after,if_pos a]
  by_cases b : prev n i ∈ S
  · unfold move
    rw [if_neg a,if_pos b,if_pos b,after_before]
  · simp only [move,a,b,if_false]

def exchange (S : Finset (Edge n)) : Equiv.Perm (Edge n) :=
  if h : S ∈ matchings (prev n) then (move_involutive h).toPerm else 1

theorem exchange_apply {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) (i : Edge n) :
    exchange S i = if i ∈ S then after n i else if prev n i ∈ S then prev n i else i := by
  rw [exchange,dif_pos h]; rfl

theorem exchange_forward {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) (i : Edge n) :
    exchange S i = after n i ↔ i ∈ S := by
  rw [exchange_apply h]
  split_ifs <;> simp_all only [across_ne,(next_ne _).symm,not_false_eq_true]

theorem exchange_inj {S T : Finset (Edge n)} (hs : S ∈ matchings (prev n))
    (ht : T ∈ matchings (prev n)) (eq : exchange S = exchange T) : S = T := by
  ext i
  rw [← exchange_forward hs,← exchange_forward ht,eq]

theorem exchange_ne {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) :
    exchange S ≠ after n ∧ exchange S ≠ prev n := by
  have twice (i : Edge n) : exchange S (exchange S i) = i := by
    rw [exchange,dif_pos h]
    exact move_involutive h i
  constructor
  · intro e
    exact two_ne (0 : Edge n) (by rw [← e,twice])
  · intro e
    have a := twice (after n (after n 0))
    rw [e,before_after,before_after] at a
    exact two_ne (0 : Edge n) a.symm

theorem exchange_insert {S : Finset (Edge n)} {i : Edge n} (hi : i ∉ S)
    (h : insert i S ∈ matchings (prev n)) (hs : S ∈ matchings (prev n)) :
    exchange (insert i S) = exchange S * Equiv.swap i (after n i) := by
  have a : prev n i ∉ S := fun h' => match_prev h (mem_insert_self i S) (mem_insert_of_mem h')
  have b : after n i ∉ S := fun h' => match_next h (mem_insert_self i S) (mem_insert_of_mem h')
  ext j
  rw [exchange_apply h,Equiv.Perm.mul_apply,exchange_apply hs]
  by_cases e : j = i
  · subst j
    rw [Equiv.swap_apply_left,if_pos (mem_insert_self _ _),if_neg b,before_after,if_neg hi]
  by_cases d : j = after n i
  · subst j
    rw [Equiv.swap_apply_right,if_neg (show after n i ∉ insert i S by simpa [next_ne] using b),
      before_after,if_pos (mem_insert_self _ _),if_neg hi,if_neg a]
  · have q : prev n j ≠ i := fun h' => d ((after n).symm_apply_eq.mp h')
    rw [Equiv.swap_apply_of_ne_of_ne e d]
    simp only [mem_insert,e,q,false_or]

theorem exchange_sign {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) :
    Equiv.Perm.sign (exchange S) = (-1)^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have e : exchange (∅ : Finset (Edge n)) = 1 := by
      ext i
      rw [exchange_apply h]; simp
    rw [e,map_one,card_empty,pow_zero]
  | @insert i S hi ih =>
    have hs : S ∈ matchings (prev n) := by
      refine match_iff.mpr (fun _ hj hj' => ?_)
      exact match_prev h (mem_insert_of_mem hj) (mem_insert_of_mem hj')
    rw [exchange_insert hi h hs,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap (next_ne i).symm,
      ih hs,card_insert_of_not_mem hi,pow_succ]

end RingPaper.Phase
