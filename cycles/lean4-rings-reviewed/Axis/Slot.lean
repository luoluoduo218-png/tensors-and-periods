import Axis.Alternating
import Slots.Raw
import Slots.Intrinsic
import ATG.Euler

/-! The same ordinary diagram, the same pin, and its actual one-slot
complex. The incoming object is the lower twist. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

abbrev Div (n : ℕ) (L : Level G) (M : ℝ) := Twist n (Signed G) (L.At M)

structure Pin (n : ℕ) (L : Level G) (M : ℝ) where
  axis : Edge n
  pole : L.At M → ℝ
  effective : ∀ v, 0 ≤ pole v

namespace Pin
variable (P : Pin n L M) (X : Div n L M)

def piece : Piece n (Signed G) (L.At M) := .pin P.axis P.pole

def lower := P.piece.lower X

def mass := ∑ v, (L.places M).β v * P.pole v

theorem permitted : Permitted (seam G) [P.piece] := by
  intro p h
  obtain rfl := List.mem_singleton.mp h
  exact P.effective

theorem single :
    Mix.Single (L.atBand M (P.lower X)) (L.atBand M X) := by
  refine ⟨.inl P.axis,?_⟩
  rintro (i|e|j) h
  · have hi : i ≠ P.axis := fun z => h (congrArg Sum.inl z)
    simp [Mix.item,Level.atBand,Level.expand,lower,piece,Piece.lower,Piece.pole,hi]
  · simp [Mix.item,Level.atBand,Level.expand,lower,piece,Piece.lower,Piece.seam]
  · simp [Mix.item,Level.atBand,Level.expand,lower,piece,Piece.lower,Piece.seam]

variable (R : Complexes n (seam G) L)

def arrow : R.R (L.atBand M (P.lower X)) ⟶ R.R (L.atBand M X) :=
  (SlotBridge.model R M).step (functions_spec G) (p:=P.piece) P.effective X

def slot :=
  ((SlotBridge.model R M).slot (functions_spec G) [P.piece] P.permitted).obj X

theorem actual : P.slot X R = mappingCone (P.arrow X R) := rfl

theorem bounded (Q : Raw n (seam G) L) (j : ℤ) (hj : j < 0 ∨ (n:ℤ)+3 < j) :
    IsZero ((H Q.Big j).obj (P.slot X Q.diagram)) := by
  by_cases e : j = -1
  · subst j
    exact Q.single (X:=L.atBand M (P.lower X)) (Y:=L.atBand M X) _ (P.single X)
  exact cone_positive (P.arrow X Q.diagram) j (Q.amplitude _ _ (by omega)) (Q.amplitude _ j hj)

end Pin

variable (R : Complexes n (seam G) L)

def reps (A : L.Divisor n (Signed G)) : FiniteH R.embed (R.R A) :=
  fun j => ⟨R.H A j,R.compare A j⟩

/-- The Cech finiteness statement concerns cohomology objects, with
no length or difference formula. -/
def SlotFinite : Prop := ∀ {m : ℝ} (P : Pin n L m) (X : Div n L m),
  Nonempty (FiniteH R.embed (P.slot X R))

theorem pin_difference (P : Pin n L M) (X : Div n L M) (c : FiniteH R.embed (P.slot X R)) :
    euler R.len (n+4) c = R.euler (L.atBand M X) - R.euler (L.atBand M (P.lower X)) := by
  exact cone_difference R.len (n+4) (P.arrow X R) (reps R _) (reps R _) c
    (R.inject (X:=L.atBand M (P.lower X)) (Y:=L.atBand M X) _)
    (R.amplitude _ _ (by omega))


end RimEuler
