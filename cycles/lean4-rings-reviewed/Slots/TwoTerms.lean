import Slots.Defect
import Slots.Surjection

/-! Formula (8) on the unlabelled divisor slots. Both small objects
exist, with the indicated realizations. Neither of them is an input. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace SlotBridge.Volume
open Propagation

private def same_factor {C : Type} [Category.{0} C] [Abelian C] {W : C}
    {A B A' B' : Subobject W} (h : A ≤ B) (k : A' ≤ B') (a : A = A') (b : B = B') :
    cokernel (Subobject.ofLE _ _ h) ≅ cokernel (Subobject.ofLE _ _ k) := by
  subst A' B'
  exact Iso.refl _


variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G} {R : Complexes n (seam G) L} {B : Control D} {s : ℝ}
    (v : Volume R D) (E : Deletion R B s) (T : Padding B)
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ)
    (hc : (seam G).cut c) (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (b : Edge n → ℝ)
    (w : Y.isWide (L.unit M) b (E.geometry T h M (reserve T)))


include v w in
theorem two_terms (base : Edge n → ℝ)
    (ch : Chain (seam G) (atEdge Y.d) Y.h (n+1)) :
    let F := functions_spec G
    let P := board Y (L.unit M) b F
    let ok := all_effective Y (L.unit M) b F
    ∃ f : finalH P R F ok true ⟶ finalH P R F ok false,
      enter P R F ok true ≫ f = enter P R F ok false ∧ Epi f ∧
      ∃ A N : R.C, Nonempty (R.embed.obj A ≅ kernel f) ∧
        Nonempty (R.embed.obj N ≅ (H R.Big (-1)).obj
          (((model R M).slot F ((finishing n false).map P.part) (ok _)).obj (P.corner ∅))) ∧
        s * (pathMass (seam G).μ Y.d *
          ((L.places M).atlas (seam G) F c M hc wc).price (Y.h (n+1))) -
          box (actual (seam G) (E.arithmetic T h) base) Y.x Y.d = R.len.val A + R.len.val N ∧
        0 ≤ R.len.val A ∧ 0 ≤ R.len.val N := by
  let F := functions_spec G
  let u := L.unit M
  let P := board Y u b F
  let ok := all_effective Y u b F
  let W := P.small R
  let d := v.concrete E T h c M hc wc Y b w
  have up : (P.chain R).Upper :=
    upper_of_reserve T v.wide P (fun U i => (le_max_left _ _).trans (w U i))
  have j : Step W := fun i hi =>
    v.slots.join F c M hc wc Y u b up i hi (absoluteLabels _ (ch.step i hi))
  have z : Stop W := v.slots.closePair F c M hc wc Y u b up
    (((L.places M).atlas (seam G) F c M hc wc).pays Y.pay)
  obtain ⟨le,f,⟨topf,epi,⟨ker⟩⟩,_⟩ := result P R F ok up j z
  have sides (a : Bool) : side W a = d.sumCuts a := by
    rw [side_eq,spanTo,W.path_span]
    rfl
  let A := cokernel (Subobject.ofLE _ _ (d.pin_le ch Y.pay))
  let N := kernel (d.branch false).f
  let e := v.identifies E T h c M hc wc Y b w
  let r := (P.reindex R F _ (end_nodup n false) (ok _)).iso ∅ (by simp)
  let i := same_factor (d.pin_le ch Y.pay) le (sides true).symm (sides false).symm
  exact ⟨f,topf,epi,A,N,⟨R.embed.mapIso i ≪≫ ker.symm⟩,⟨e ≪≫ (H R.Big (-1)).mapIso r⟩,
    v.exact_defect E T h c M hc wc Y b w base ch N e,R.len.nn A,R.len.nn N⟩

end SlotBridge.Volume
