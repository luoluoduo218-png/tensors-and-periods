import Slots.Blocks

/-! The differential in Vol. I lines 5705–5721. Deleting one
position changes the sign once per selected earlier position.
The internal differential changes sign once per selected position.
All other blocks vanish. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
namespace SlotBridge.Mask

variable {J : Type} {s : List J} {D : Type*} [Category D] [Abelian D]

def signed {A B : D} : ℕ → (A ⟶ B) → (A ⟶ B)
  | 0, f => f
  | k+1, f => -(signed k f)

/-- A single position changes from on to off. k counts the earlier
positions selected in the source subset, independently of the label values. -/
inductive Deletes : {s : List J} → Mask s → Mask s → ℕ → Prop
  | head (a : J) {s : List J} (m : Mask s) : Deletes (on a m) (off a m) 0
  | skip (a : J) {s : List J} {m r : Mask s} {k : ℕ} (h : Deletes m r k) :
      Deletes (off a m) (off a r) k
  | pass (a : J) {s : List J} {m r : Mask s} {k : ℕ} (h : Deletes m r k) :
      Deletes (on a m) (on a r) (k+1)

variable {m r : Mask s} {k : ℕ}

theorem Deletes.same_index (h : Deletes m r k) (j : ℤ) :
    m.index j = r.index (j+1) := by
  induction h generalizing j with
  | head => rfl
  | skip _ _ ih => exact ih j
  | pass _ _ ih => exact ih (j+1)

variable [DecidableEq J]

theorem Deletes.sub (h : Deletes m r k) (T : Finset J) : r.loc T ⊆ m.loc T := by
  induction h generalizing T with
  | head a m => exact m.monotone (subset_insert a T)
  | skip _ _ ih => exact ih T
  | pass a _ ih => exact ih (insert a T)

variable (X : Cube J D)

/-- Internal differential on a summand, with sign (−1)^q. -/
theorem internal (m : Mask s) (T : Finset J) (j : ℤ) :
    d X m m T j = signed m.count ((X.obj (m.loc T)).d (m.index j) (m.index (j+1))) := by
  induction m generalizing T j with
  | nil => simp [d,into,out,Cube.K,Cube.total,index,loc,signed,count]
  | off a m ih => rw [d00]; exact ih T j
  | on a m ih => rw [d11,ih]; rfl

/-- The actual component of the twist increase. The transport in
the target is only the equality of the two internal degrees. -/
def increase (h : Deletes m r k) (T : Finset J) (j : ℤ) :
    m.block X T j ⟶ r.block X T (j+1) :=
  (X.up (h.sub T)).f (m.index j) ≫
    eqToHom (congrArg (X.obj (r.loc T)).X (h.same_index j))

theorem deletion (h : Deletes m r k) (T : Finset J) (j : ℤ) :
    d X m r T j = signed k (increase X h T j) := by
  induction h generalizing T j with
  | head a m =>
    rw [delete_head,signed,increase]
    exact (comp_id _).symm
  | skip a h ih => rw [d00]; exact ih T j
  | pass a h ih => rw [d11,ih]; rfl

theorem no_other (m r : Mask s) (different : m ≠ r) (none : ∀ k, ¬ Deletes m r k)
    (T : Finset J) (j : ℤ) : d X m r T j = 0 := by
  induction m generalizing T j with
  | nil => cases r; exact (different rfl).elim
  | off a m ih =>
    cases r with
    | off _ r =>
      rw [d00]
      exact ih r (fun e => different (congrArg (off a) e))
        (fun k h => none k (.skip a h)) T j
    | on _ r => exact d01 _ _ _ _ _ _
  | on a m ih =>
    cases r with
    | off _ r =>
      apply delete_wrong
      rintro rfl
      exact none 0 (.head a m)
    | on _ r =>
      rw [d11,ih r (fun e => different (congrArg (on a) e))
        (fun k h => none (k+1) (.pass a h)),neg_zero]

/-- Double-slot sanity check in the order A,B. The first two
entries read (−1,+1) and the last two (+1,+1). -/
theorem pair (a b : J) (T : Finset J) (j : ℤ) :
    d X (on a (on b nil)) (on a (off b nil)) T j =
      -((X.inc (insert a T) b).f (j+1+1)) ∧
    d X (on a (on b nil)) (off a (on b nil)) T j =
      (X.up (insert_subset_insert b (subset_insert a T))).f (j+1+1) ∧
    d X (on a (off b nil)) (off a (off b nil)) T (j+1) =
      (X.inc T a).f (j+1+1) ∧
    d X (off a (on b nil)) (off a (off b nil)) T (j+1) =
      (X.inc T b).f (j+1+1) := by
  rw [d11,delete_head,delete_head,delete_head,d00,delete_head]
  exact ⟨rfl,rfl,rfl,rfl⟩

end SlotBridge.Mask
