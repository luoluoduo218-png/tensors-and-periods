import Slots.Pieces
/-! The directed label e represents one undirected edge. The
closing label uses the opposite order in the thickness convention. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

abbrev after (n : ℕ) := finRotate (n+3)
def ends (e : Edge n) : Finset (Edge n) := {e, after n e}

theorem next_value (e : Edge n) :
    (after n e).val = if e = close n then 0 else e.val + 1 := by
  rw [finRotate_succ_apply, Fin.val_add_one]

theorem next_ne (e : Edge n) : after n e ≠ e := by
  intro h
  have a := next_value e
  rw [h] at a
  split at a
  · rename_i t; rw [t] at a
    simp [close] at a
  · omega

theorem two_ne (e : Edge n) : after n (after n e) ≠ e := by
  intro h
  have a := next_value (after n e)
  rw [h] at a
  have b := next_value e
  have c : (close n).val = n+2 := rfl
  by_cases he : e = close n
  · rw [if_pos he] at b
    rw [if_neg (show after n e ≠ close n from fun q => by rw [q,c] at b; omega),b,he,c] at a
    omega
  · rw [if_neg he] at b
    split at a
    · rename_i q
      rw [q,c] at b
      omega
    · omega

theorem previous_ne (i : Edge n) : prev n i ≠ i :=
  fun h => next_ne i (((after n).eq_symm_apply.mp h.symm))

theorem incident_iff (v e : Edge n) : v ∈ ends e ↔ e = v ∨ e = prev n v := by
  rw [ends,mem_insert,mem_singleton]
  exact or_congr eq_comm (eq_comm.trans (after n).eq_symm_apply.symm)

theorem simple (e : Edge n) : (ends e).card = 2 := card_pair (next_ne e).symm

theorem edge_inj : Function.Injective (ends (n:=n)) := by
  intro e f h
  have a : e ∈ ends f := by rw [← h]; simp [ends]
  have b : f ∈ ends e := by rw [h]; simp [ends]
  simp only [ends,mem_insert,mem_singleton] at a b
  rcases a with rfl | a
  · rfl
  rcases b with rfl | b
  · rfl
  exact False.elim (two_ne e (by rw [← b,← a]))

/-- Check the actual guards' sorted chart endpoints as well. -/
theorem oriented (e : Edge n) :
    let u := SlotBridge.Side.ends (n:=n) (.inl e)
    if e = close n then u = ((after n e).val,e.val) else u = (e.val,(after n e).val) := by
  by_cases he : e = close n
  · subst e; simp [SlotBridge.Side.ends,next_value,close]
  · simp only [SlotBridge.Side.ends,next_value,he,if_false]


end RimEuler
