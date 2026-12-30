import Axis.Pull
import Axis.Source

/-! Pullback of an actual unary slot. Both the uncut complex and
the entire mapping cone are unchanged after reindexing. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Rebase
variable (b : Fin n → Signed G) (r : Edge n → ℝ)

variable (Q : Raw n (seam G) L)

private def cone (X Y : L.Divisor n (Signed G)) (h : Below (seam G) X.val Y.val) :=
  mappingCone (Q.up (X:=X) (Y:=Y) h)

private theorem cones {X Y U V : L.Divisor n (Signed G)}
    (f : Below (seam G) X.val Y.val) (g : Below (seam G) U.val V.val)
    (a : X = U) (d : Y = V) : cone Q X Y f = cone Q U V g := by
  subst U V
  rfl

theorem put_lower (P : Pin n L M) (X : Div n L M) :
    put b r (P.lower X) = P.lower (put b r X) := commute b r X P.piece

theorem same_complex (X : Div n L M) (q : Stage n L M) :
    complex (pull b r Q).diagram X q = complex Q.diagram (put b r X) q := by
  cases q with
  | none => exact congrArg Q.R (at_band b r X)
  | some P =>
    have k (Y : Div n L M) : Below (seam G)
        (L.atBand M (P.lower Y)).val (L.atBand M Y).val :=
      L.expand_below (Piece.lower_le (functions_spec G) (p:=P.piece) P.effective Y)
    exact cones Q (X:=send b r (L.atBand M (P.lower X))) (Y:=send b r (L.atBand M X))
      (U:=L.atBand M (P.lower (put b r X))) (V:=L.atBand M (put b r X))
      (send_order b r (X:=L.atBand M (P.lower X)) (Y:=L.atBand M X) (k X))
      (k (put b r X)) ((at_band b r _).trans (congrArg (L.atBand M) (put_lower b r P X)))
      (at_band b r X)

theorem measured (X : Div n L M) (q : Stage n L M) (z : ℝ) :
    (∃ c : FiniteH (pull b r Q).diagram.embed (complex (pull b r Q).diagram X q),
      euler (pull b r Q).diagram.len (n+4) c = z) ↔
    (∃ c : FiniteH Q.diagram.embed (complex Q.diagram (put b r X) q),
      euler Q.diagram.len (n+4) c = z) := by
  change (∃ c : FiniteH Q.embed (complex (pull b r Q).diagram X q),
      euler Q.len (n+4) c = z) ↔ _
  rw [same_complex]
  rfl

theorem put_same (q : Stage n L M) {X Y : Div n L M} (e : Paper.same q X Y) :
    Paper.same q (put b r X) (put b r Y) := by
  refine ⟨fun j hj => ?_,fun s hs => ?_⟩
  · simp only [put,e.1 j hj]
  · have h := e.2 s hs
    rcases s with k|j
    · exact h
    · exact congrArg (fun z => z + b j) h

theorem put_plus (X : Div n L M) (i : Edge n) (P : L.At M → ℝ) :
    put b r (Paper.plus X i P) = Paper.plus (put b r X) i P := by
  refine twist_ext (fun j v => ?_) (fun _ => rfl) (fun _ => rfl)
  simp only [put,Paper.plus]
  ring


end Rebase
end RimEuler
