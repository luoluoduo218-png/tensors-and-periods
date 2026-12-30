import Axis.Band

/-! Reindex the unary and auxiliary coordinates simultaneously. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Rebase

variable (b : Fin n → Signed G) (r : Edge n → ℝ)

def put (X : Div n L M) : Div n L M where
  unary i v := X.unary i v - r i * L.unit M v
  rim := X.rim
  chord := X.chord + b

theorem pole_shift (h : ∑ v, L.archWeight v = 1) (X : Div n L M) (i : Edge n) :
    unaryMass (L.places M).β (put b r X) i =
      unaryMass (L.places M).β X i - r i := by
  unfold unaryMass
  simp only [put,mul_sub,sum_sub_distrib]
  have e : (∑ v, (L.places M).β v * (r i * L.unit M v)) =
      r i * ∑ v, (L.places M).β v * L.unit M v := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,L.normalized h,mul_one]

theorem order {X Y : Div n L M} (u : Below (seam G) X Y) :
    Below (seam G) (put b r X) (put b r Y) := by
  refine ⟨fun i v => sub_le_sub_right (u.1 i v) _,u.2.1,?_⟩
  intro j t g
  exact add_le_add_right (u.2.2 j t g) ((b j g).val t)

theorem commute (X : Div n L M) (p : Piece n (Signed G) (L.At M)) :
    put b r (p.lower X) = p.lower (put b r X) := by
  refine twist_ext (fun i v => ?_) (fun _ => rfl) (fun j => ?_)
  · simp only [put,Piece.lower]
    ring
  · simp only [put,Piece.lower,Pi.add_apply]
    abel

end Rebase

end RimEuler
