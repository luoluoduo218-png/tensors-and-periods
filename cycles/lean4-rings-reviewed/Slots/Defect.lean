import Slots.Closing
import Slots.Assemble
import ATG.Defect

/-! In equation (8), the second nonnegative summand is genuinely
the length of H⁻¹ of the closed slot, with a plus sign. Its value
is independent of the representative in the small category. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic

namespace SlotBridge.Volume

variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G} {R : Complexes n (seam G) L} {B : Control D} {s : ℝ}
    (v : Volume R D) (E : Deletion R B s) (T : Padding B)
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ)
    (hc : (seam G).cut c) (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (b : Edge n → ℝ)
    (w : Y.isWide (L.unit M) b (E.geometry T h M (reserve T)))

def concrete (v : Volume R D) (E : Deletion R B s) (T : Padding B)
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ)
    (hc : (seam G).cut c) (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (b : Edge n → ℝ)
    (w : Y.isWide (L.unit M) b (E.geometry T h M (reserve T))) :=
  Y.diagram (L.unit M) b (E.geometry T h M (reserve T)) (functions_spec G)
    (L.normalized h M) w ((v.laws E T h).maps c M hc wc Y b w)

def identifies :
    R.embed.obj (kernel ((v.concrete E T h c M hc wc Y b w).branch false).f) ≅
    (H R.Big (-1)).obj
      (((board Y (L.unit M) b (functions_spec G)).chain R).K (finishing n false) ∅) :=
  v.slots.branch_negative _ (path_forest Y (L.unit M) b (functions_spec G) _ le_rfl)
    (upper_of_reserve T v.wide _ (fun U i => (le_max_left _ _).trans (w U i))) false

theorem exact_defect (base : Edge n → ℝ)
    (ch : Chain (seam G) (atEdge Y.d) Y.h (n+1))
    (N : R.C) (e : R.embed.obj N ≅ (H R.Big (-1)).obj
      (((board Y (L.unit M) b (functions_spec G)).chain R).K (finishing n false) ∅)) :
    s * (pathMass (seam G).μ Y.d *
      ((L.places M).atlas (seam G) (functions_spec G) c M hc wc).price (Y.h (n+1))) -
      box (actual (seam G) (E.arithmetic T h) base) Y.x Y.d =
      R.len.val (cokernel (Subobject.ofLE _ _
        ((v.concrete E T h c M hc wc Y b w).pin_le ch Y.pay))) + R.len.val N := by
  have iden := v.identifies E T h c M hc wc Y b w
  have len := R.len.iso (R.embed.preimageIso (iden ≪≫ e.symm))
  rw [← len]
  exact (v.concrete E T h c M hc wc Y b w).defect B.family s
    (fun _ _ => rfl) base ch Y.pay

end SlotBridge.Volume
