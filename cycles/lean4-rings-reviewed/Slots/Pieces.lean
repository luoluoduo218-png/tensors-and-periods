import ATG.Geometry

/-!
Arithmetic names for the cuts at a fixed band. The ordered pair of the
closing seam is (0,n+2), as is that of the last guard. These are two
different labels and can be subtracted simultaneously.
-/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

abbrev Side (n : ℕ) := Edge n ⊕ Fin n

namespace Side
variable {n : ℕ}

def ends : Side n → ℕ × ℕ
  | .inl i => if i = close n then (0,n+2) else (i.val,i.val+1)
  | .inr j => (0,j.val+2)

theorem oriented (e : Side n) : e.ends.1 < e.ends.2 ∧ e.ends.2 < n+3 := by
  rcases e with i|j
  · rw [ends]
    split
    · simp
    · rename_i hi
      have : i.val ≠ n+2 := fun k => hi (Fin.ext k)
      simp only
      omega
  · simp only [ends]
    omega

end Side

inductive Piece (n : ℕ) (S I : Type) where
  | edge (side : Side n) (x : S)
  | pin (i : Edge n) (P : I → ℝ)

namespace Piece
variable {n : ℕ} {S G I : Type} [AddCommGroup S] [Group G]

def pole : Piece n S I → Edge n → I → ℝ
  | .pin k P, i, v => if i = k then P v else 0
  | .edge _ _, _, _ => 0

def seam : Piece n S I → Side n → S
  | .edge p x, q => if q = p then x else 0
  | .pin _ _, _ => 0

def lower (p : Piece n S I) (D : Twist n S I) : Twist n S I where
  unary i v := D.unary i v - p.pole i v
  rim i := D.rim i - p.seam (.inl i)
  chord j := D.chord j - p.seam (.inr j)

def Effective (A : Seam S G) : Piece n S I → Prop
  | .pin _ P => ∀ v, 0 ≤ P v
  | .edge _ x => A.cut x

/-- A certificate of the part of the forest theorem used here. Each
adjoined compact edge introduces a fresh right endpoint. -/
inductive Leaves (A : Seam S G) : List (Piece n S I) → Prop
  | nil : Leaves A []
  | node {p : Side n} {x : S} {s : List (Piece n S I)}
      (rest : Leaves A s) (cut : A.cut x)
      (fresh : ∀ q y, Piece.edge q y ∈ s →
        p.ends.2 ≠ q.ends.1 ∧ p.ends.2 ≠ q.ends.2) :
      Leaves A (.edge p x :: s)

/-- All previously present vertices are allowed. A single mark in
the entire forest in particular gives at most one per component. -/
inductive Forest (A : Seam S G) : List (Piece n S I) → Prop
  | bare {s} (h : Leaves A s) : Forest A s
  | one {s} (i : Edge n) (P : I → ℝ) (h : Leaves A s) (hp : ∀ v, 0 ≤ P v) :
      Forest A (.pin i P :: s)

/-- Label positions, including the re-use of the first path edge
as guard 0. Interior auxiliary positions are precisely Fin n. -/
def named (P : I → ℝ) (d : Edge n → S) (h : ℕ → S) : Tag n → Piece n S I
  | .inl i => .edge (.inl i) (d i)
  | .inr (.inr _) => .pin (close n) P
  | .inr (.inl j) =>
    .edge (if hj : j.val < n then .inr ⟨j.val,hj⟩ else .inl (close n)) (h (j.val+1))

omit [AddCommGroup S] in
theorem named_pole (P : I → ℝ) (d : Edge n → S) (h : ℕ → S)
    (a : Tag n) (i : Edge n) (v : I) :
    (named P d h a).pole i v =
      if i = close n ∧ lastTag n true = a then P v else 0 := by
  rcases a with a|a|a <;> simp [named,pole,lastTag]

theorem named_rim (P : I → ℝ) (d : Edge n → S) (h : ℕ → S)
    (a : Tag n) (i : Edge n) :
    (named P d h a).seam (.inl i) =
      (if Sum.inl i = a then d i else 0) +
      (if i = close n ∧ guardTag n (n+1) = a then h (n+1) else 0) := by
  rw [show guardTag n (n+1) = Sum.inr (.inl (Fin.last n)) from aux_tag (Fin.last n)]
  rcases a with k|j|u
  · by_cases e : i = k
    · subst k; simp [named,seam]
    simp [named,seam,e]
  · by_cases e : j.val < n
    · have t : Fin.last n ≠ j := fun w => by rw [← w] at e; exact lt_irrefl n e
      simp [named,seam,e,t]
    · have z : j = Fin.last n := Fin.ext (by simp; omega)
      subst j
      simp [named,seam]
  · simp [named,seam]

theorem named_chord (P : I → ℝ) (d : Edge n → S) (h : ℕ → S)
    (a : Tag n) (j : Fin n) :
    (named P d h a).seam (.inr j) =
      if guardTag n (j.val+1) = a then h (j.val+1) else 0 := by
  rw [show guardTag n (j.val+1) = Sum.inr (.inl j.castSucc) from aux_tag j.castSucc]
  rcases a with k|i|u
  · simp [named,seam]
  · by_cases e : i.val < n
    · have q : j = (⟨i.val,e⟩ : Fin n) ↔ j.castSucc = i := by simp [Fin.ext_iff]
      by_cases r : j.castSucc = i
      · subst i; simp [named,seam,j.isLt]
      simp [named,seam,e,q,r]
    have r : j.castSucc ≠ i := fun w => e (w ▸ j.isLt : i.val < n)
    simp [named,seam,e,r]
  · simp [named,seam]

end Piece

/-- A grid over the divisor poset. Each fresh coordinate really
subtracts its specified cut. No properties about cohomology here. -/
structure Board (n : ℕ) {S G : Type} [AddCommGroup S] [Group G] (A : Seam S G) (I : Type) where
  corner : Finset (Tag n) → Twist n S I
  part : Tag n → Piece n S I
  step : ∀ U a, a ∉ U → corner (insert a U) = (part a).lower (corner U)
  anti : ∀ {T U}, T ⊆ U → Below A (corner U) (corner T)

end SlotBridge
