import Axis.Pull
import Slots.Original

/-! Equality of the entire diagrams on every labelled board, not
just at the Euler characteristic or on individual objects. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Rebase
variable (b : Fin n → Signed G) (r : Edge n → ℝ)

def board (B : Board n (seam G) (L.At M)) : Board n (seam G) (L.At M) where
  corner U := put b r (B.corner U)
  part := B.part
  step U a ha := by rw [B.step U a ha,commute]
  anti v := order b r (B.anti v)

variable (Q : Raw n (seam G) L)

private def grid (f : Finset (Tag n) → L.Divisor n (Signed G))
    (anti : ∀ {U V}, U ⊆ V → Below (seam G) (f V).val (f U).val) :
    Cube (Tag n) Q.Big where
  obj U := Q.R (f U)
  up {U V} h := Q.up (X:=f V) (Y:=f U) (anti h)
  ident U := Q.ident (f U)
  comp {U V W} h k := Q.comp (X:=f W) (Y:=f V) (Z:=f U) (anti k) (anti h)

private theorem grids {f g : Finset (Tag n) → L.Divisor n (Signed G)}
    (ef : ∀ {U V}, U ⊆ V → Below (seam G) (f V).val (f U).val)
    (eg : ∀ {U V}, U ⊆ V → Below (seam G) (g V).val (g U).val)
    (e : ∀ U, f U = g U) : grid Q f ef = grid Q g eg := by
  have eq := funext e
  subst g
  rfl

theorem same_cube (B : Board n (seam G) (L.At M)) :
    B.chain (pull b r Q).diagram = (board b r B).chain Q.diagram := by
  exact grids Q (f:=fun U => send b r (L.atBand M (B.corner U)))
    (g:=fun U => L.atBand M (put b r (B.corner U)))
    (fun {U V} h => send_order b r (X:=L.atBand M (B.corner V)) (Y:=L.atBand M (B.corner U))
      (L.expand_below (B.anti h))) (fun h => L.expand_below (order b r (B.anti h)))
    (fun _ => at_band b r _)

theorem guard (B : Board n (seam G) (L.At M)) (u v g : Tag n)
    (t : Guards Q.diagram (board b r B) u v g) :
    Guards (pull b r Q).diagram B u v g := by
  intro j
  rw [same_cube]
  exact t j

theorem frame (o : SlotBridge.Frame Q.diagram) :
    SlotBridge.Frame (pull b r Q).diagram where
  forest {M} B U s nd clean f j hj := by
    rw [same_cube]
    exact o.forest (board b r B) U s nd clean f j hj
  rule3 B a d g nd p := guard b r Q B _ _ _ (o.rule3 (board b r B) a d g nd p)
  rule4 B a d g nd p := guard b r Q B _ _ _ (o.rule4 (board b r B) a d g nd p)


end Rebase
end RimEuler
