import Slots.Pieces

/-! Arithmetic interpretation of the entire finite cube. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {n : ℕ} {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G}

omit [AddCommGroup S] in
theorem twist_ext {X Y : Twist n S I}
    (u : ∀ i v, X.unary i v = Y.unary i v)
    (r : ∀ i, X.rim i = Y.rim i) (c : ∀ j, X.chord j = Y.chord j) : X = Y := by
  cases X
  cases Y
  cases funext (fun i => funext (u i))
  cases funext r
  cases funext c
  rfl

private theorem adding {J V : Type} [DecidableEq J] [AddCommGroup V]
    {a : J} {U : Finset J} (ha : a ∉ U) (j : J) (v : V) :
    (if j ∈ insert a U then v else 0) =
      (if j ∈ U then v else 0) + (if j = a then v else 0) := by
  by_cases e : j = a
  · subst j; simp [ha]
  simp [e]

theorem fresh_step (u P : I → ℝ) (b : Edge n → ℝ) (x d : Edge n → S)
    (h : ℕ → S) (U : Finset (Tag n)) (a : Tag n) (ha : a ∉ U) :
    twist u P b x d h (insert a U) =
      (Piece.named P d h a).lower (twist u P b x d h U) := by
  apply twist_ext
  · intro i v
    simp only [Piece.lower,Piece.named_pole,twist]
    by_cases hi : i = close n
    · simp only [hi,true_and,adding ha,sub_add_eq_sub_sub]
    simp [hi]
  · intro i
    simp only [Piece.lower,Piece.named_rim,twist]
    have main (V : Finset (Tag n)) :
        (if Sum.inl i ∈ V then 0 else d i) = d i - (if Sum.inl i ∈ V then d i else 0) := by
      split <;> simp
    rw [main,main U,adding ha]
    by_cases hi : i = close n
    · simp only [hi,true_and,adding ha]
      abel
    simp only [hi,false_and,if_false]
    abel
  · intro j
    simp only [Piece.lower,Piece.named_chord,twist,adding ha,sub_add_eq_sub_sub]

variable {M : ℝ} {c : S} {T : Atlas A c M}

def board (Y : Family n T) (u : T.Place → ℝ) (b : Edge n → ℝ)
    (F : Functions A) : Board n A T.Place where
  corner := Y.atSet u b
  part := Piece.named (T.duration (Y.h (n+1))) Y.d Y.h
  step := fresh_step u _ b _ _ _
  anti h := Y.monotone u b F h

namespace Board
variable (B : Board n A I)

def subtract (D : Twist n S I) (V : Finset (Tag n)) : Twist n S I where
  unary i v := D.unary i v - ∑ a ∈ V, (B.part a).pole i v
  rim i := D.rim i - ∑ a ∈ V, (B.part a).seam (.inl i)
  chord j := D.chord j - ∑ a ∈ V, (B.part a).seam (.inr j)

/-- Identification of every summand in Vol. I, not just the top one. -/
theorem summand (U V : Finset (Tag n)) (h : Disjoint U V) :
    B.corner (U ∪ V) = B.subtract (B.corner U) V := by
  induction V using Finset.induction_on with
  | empty =>
    apply twist_ext <;> simp [subtract]
  | @insert a V ha ih =>
    rw [Finset.disjoint_insert_right] at h
    have fresh : a ∉ U ∪ V := by simp [ha,h.1]
    rw [Finset.union_insert, B.step _ _ fresh, ih h.2]
    apply twist_ext <;> intros <;> simp only [Piece.lower,subtract,Finset.sum_insert ha] <;> abel

end Board
end SlotBridge
