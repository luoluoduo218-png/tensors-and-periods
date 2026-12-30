import Slots.Cube

/-! The cone model has exactly the direct-sum components of the
subset totalization. A Mask chooses positions of a list. Equal
labels at different positions are still different positions. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset

namespace SlotBridge

variable {J : Type}
inductive Mask : List J → Type
  | nil : Mask []
  | off (a : J) {s : List J} (m : Mask s) : Mask (a :: s)
  | on (a : J) {s : List J} (m : Mask s) : Mask (a :: s)

namespace Mask

variable {s : List J}

def count : {s : List J} → Mask s → ℕ
  | _, .nil => 0
  | _, .off _ m => m.count
  | _, .on _ m => m.count + 1

def index : {s : List J} → Mask s → ℤ → ℤ
  | _, .nil, j => j
  | _, .off _ m, j => m.index j
  | _, .on _ m, j => m.index (j+1)

theorem degree (m : Mask s) (j : ℤ) : m.index j = j + (m.count : ℤ) := by
  induction m generalizing j with
  | nil => simp [index,count]
  | off _ _ ih => exact ih _
  | on _ _ ih => rw [index,count,ih]; omega

variable [DecidableEq J]

def loc : {s : List J} → Mask s → Finset J → Finset J
  | _, .nil, T => T
  | _, .off _ m, T => m.loc T
  | _, .on a m, T => m.loc (insert a T)

theorem monotone (m : Mask s) {T U : Finset J} (h : T ⊆ U) : m.loc T ⊆ m.loc U := by
  induction m generalizing T U with
  | nil => exact h
  | off _ _ ih => exact ih h
  | on a _ ih => exact ih (insert_subset_insert a h)

theorem union (m : Mask s) (T : Finset J) : m.loc T = T ∪ m.loc ∅ := by
  induction m generalizing T with
  | nil => simp [loc]
  | off _ _ ih => exact ih T
  | on a m ih =>
    simp only [loc, ih (insert a T), ih (insert a ∅)]
    ext v
    simp [or_left_comm,or_assoc,or_comm]

variable {D : Type*} [Category D] [Abelian D] (X : Cube J D)
abbrev block (m : Mask s) (T : Finset J) (j : ℤ) :=
  (X.obj (m.loc T)).X (m.index j)

def into : {s : List J} → (m : Mask s) → (T : Finset J) → (j : ℤ) →
    m.block X T j ⟶ (X.K s T).X j
  | _, .nil, _, _ => 𝟙 _
  | _, .off a (s:=r) m, T, j =>
    into m T j ≫ (mappingCone.inr ((X.total r).inc T a)).f j
  | _, .on a (s:=r) m, T, j =>
    into m (insert a T) (j+1) ≫ (mappingCone.inl ((X.total r).inc T a)).v (j+1) j (by omega)

def out : {s : List J} → (m : Mask s) → (T : Finset J) → (j : ℤ) →
    (X.K s T).X j ⟶ m.block X T j
  | _, .nil, _, _ => 𝟙 _
  | _, .off a (s:=r) m, T, j =>
    (mappingCone.snd ((X.total r).inc T a)).v j j (add_zero _) ≫ out m T j
  | _, .on a (s:=r) m, T, j =>
    (mappingCone.fst ((X.total r).inc T a)).1.v j (j+1) rfl ≫ out m (insert a T) (j+1)

theorem diagonal (m : Mask s) (T : Finset J) (j : ℤ) :
    m.into X T j ≫ m.out X T j = 𝟙 _ := by
  induction m generalizing T j with
  | nil => simp [into,out]
  | off _ _ ih => simp [into,out,ih]; rfl
  | on _ _ ih => simp [into,out,ih]; rfl

theorem orthogonal (m r : Mask s) (T : Finset J) (j : ℤ) (ne : m ≠ r) :
    m.into X T j ≫ r.out X T j = 0 := by
  induction m generalizing T j with
  | nil => cases r; exact (ne rfl).elim
  | off a _ ih =>
    cases r with
    | off _ q => simpa [into,out] using ih q T j (fun e => ne (congrArg (off a) e))
    | on _ _ => simp [into,out]
  | on a _ ih =>
    cases r with
    | off _ _ => simp [into,out]
    | on _ q => simpa [into,out] using ih q (insert a T) (j+1) (fun e => ne (congrArg (on a) e))

/-- The summand inclusions are jointly epic. -/
theorem ext_from (T : Finset J) (j : ℤ) {Z : D} {f g : (X.K s T).X j ⟶ Z}
    (h : ∀ m : Mask s, m.into X T j ≫ f = m.into X T j ≫ g) : f = g := by
  induction s generalizing T j with
  | nil => simpa [into] using h nil
  | cons a s ih =>
    apply mappingCone.ext_from ((X.total s).inc T a) (j+1) j rfl
    · apply ih (insert a T) (j+1)
      intro m
      simpa only [into,assoc] using h (on a m)
    · apply ih T j
      intro m
      simpa only [into,assoc] using h (off a m)

/-- Dually the projections are jointly monic. -/
theorem ext_to (T : Finset J) (j : ℤ) {Z : D} {f g : Z ⟶ (X.K s T).X j}
    (h : ∀ m : Mask s, f ≫ m.out X T j = g ≫ m.out X T j) : f = g := by
  induction s generalizing T j with
  | nil => simpa [out] using h nil
  | cons a s ih =>
    apply mappingCone.ext_to ((X.total s).inc T a) j (j+1) rfl
    · apply ih (insert a T) (j+1)
      intro m
      simpa only [out,assoc] using h (on a m)
    · apply ih T j
      intro m
      simpa only [out,assoc] using h (off a m)

end Mask
end SlotBridge
