import Slots.Grid
import Slots.Payments

/-!
The three external results used on slots. Each statement is about
an actual cochain complex in the large category, for arbitrary boards.
Neither quotient objects, lengths, nor the cycle formula enter here.
We use only the negative range of the forest bound and the indicated
two cases of propagation. See Vol. I 5774–5815 and 6424–6451.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {A : Seam S G} {n : ℕ} {L : Level G} {M : ℝ}

/-- Two distinct compact cuts on the same ordered pair of axes
(disjoint supports) and a paid pin at its second endpoint. -/
def PaidContact (L : Level G) (A : Seam S G) (M : ℝ) (a b g : Piece n S (L.At M)) : Prop :=
  ∃ (p : Side n) (i : Edge n) (x y : S) (P : L.At M → ℝ),
    p.ends.2 = i.val ∧ a = .edge p x ∧ b = .edge p y ∧ g = .pin i P ∧
    A.cut x ∧ A.cut y ∧ (∀ t z, ¬ (0 < A.val x t z ∧ 0 < A.val y t z)) ∧
    Covers L A x y (extendPin L M P)

/-- The guard acts from D−G to D. Its induced map vanishes on
cohomology. No assertion that the cochain map itself is zero. -/
def Guards (R : Complexes n A L) (B : Board n A (L.At M)) (a b g : Tag n) : Prop :=
  ∀ j : ℤ, (H R.Big j).map (((B.chain R).total [a,b]).inc ∅ g) = 0

structure Frame (R : Complexes n A L) : Prop where
  forest : ∀ {M : ℝ} (B : Board n A (L.At M)) (U : Finset (Tag n)) (s : List (Tag n)),
    s.Nodup → Disjoint U (Link.labels s) → Piece.Forest A (s.map B.part) →
    ∀ j : ℤ, j < 0 → IsZero ((H R.Big j).obj ((B.chain R).K s U))
  rule3 : ∀ {M : ℝ} (B : Board n A (L.At M)) (a b g : Tag n),
    [a,b,g].Nodup → PaidContact L A M (B.part a) (B.part b) (B.part g) →
    Guards R B a b g
  rule4 : ∀ {M : ℝ} (B : Board n A (L.At M)) (a b g : Tag n),
    [a,b,g].Nodup → ThreeAxes A (B.part a) (B.part b) (B.part g) →
    Guards R B a b g

/-- The fixed-level payment predicate is verified before any invocation
of the propagation rule. -/
theorem close_config (L : Level G) (F : Functions A) (c : S) (M : ℝ)
    (hc : A.cut c) (wc : window A c (-M) (-1))
    (Y : Family n ((L.places M).atlas A F c M hc wc))
    (u : L.At M → ℝ) (b : Edge n → ℝ)
    (paid : ∀ v, 0 ≤ ((L.places M).atlas A F c M hc wc).duration (Y.h (n+1)) v ∧
      ∀ t ∈ ((L.places M).atlas A F c M hc wc).tests (Y.h (n+1)) v,
        t ≤ ((L.places M).atlas A F c M hc wc).duration (Y.h (n+1)) v) :
    PaidContact L A M ((board Y u b F).part (guardTag n (n+1)))
      ((board Y u b F).part (lastTag n false)) ((board Y u b F).part (lastTag n true)) := by
  obtain ⟨h₁,h₂,h₃,e⟩ := end_pair Y u b F
  obtain ⟨ρ,_,le,ha⟩ := Y.tiny
  have small : ρ < Real.log 2 := le.trans_le (min_le_right _ _)
  refine ⟨.inl (close n),close n,Y.h (n+1),c,_,congrArg Prod.snd e,h₁,h₂,h₃,
    Y.guards _ le_rfl,hc,separated _ _ (thin_window ha) wc,?_⟩
  exact covers L F hc wc ha small _ paid

end SlotBridge
