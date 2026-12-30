import Slots.Changes
import Slots.Grid

/-! Increases of the underlying twist with fixed cuts and reorderings
of the active list. All comparisons have the specified top map. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine

namespace SlotBridge

variable {n : ℕ} {S G I : Type} [AddCommGroup S] [Group G]
    {A : Seam S G} {L : Level G} {M : ℝ}

theorem lower_below (F : Functions A) {X Y : Twist n S I} (p : Piece n S I)
    (h : Below A X Y) : Below A (p.lower X) (p.lower Y) := by
  refine ⟨fun i v => sub_le_sub_right ?_ _,?_,?_⟩
  · exact h.1 i v
  · intro i x g
    simp only [Piece.lower,val_sub F]
    exact sub_le_sub_right (h.2.1 _ _ _) _
  · intro j x g
    simp only [Piece.lower,val_sub F]
    exact sub_le_sub_right (h.2.2 _ _ _) _

namespace Board
theorem all_corners (F : Functions A) (B C : Board n A I)
    (fixed : B.part = C.part) (top : Below A (B.corner ∅) (C.corner ∅)) :
    ∀ T, Below A (B.corner T) (C.corner T) := by
  intro T
  induction T using Finset.induction_on with
  | empty => exact top
  | @insert a T ha ih =>
    rw [B.step _ _ ha,C.step _ _ ha,fixed]
    exact lower_below F _ ih

variable [Fintype G] (R : Complexes n A L) {B C : Board n A (L.At M)}
    (inc : ∀ T, Below A (B.corner T) (C.corner T))

def chainChange : Change (B.chain R) (C.chain R) where
  app T := R.up (X:=B.atCorner T) (Y:=C.atCorner T) (L.expand_below (inc T))
  comm {U V} h := by
    exact (R.comp (X:=B.atCorner V) (Y:=B.atCorner U) (Z:=C.atCorner U)
      (L.expand_below (B.anti h)) (L.expand_below (inc U))).trans
      (R.comp (X:=B.atCorner V) (Y:=C.atCorner V) (Z:=C.atCorner U)
        (L.expand_below (inc V)) (L.expand_below (C.anti h))).symm

def sectionChange : SmallChange (B.small R) (C.small R) where
  app T := (R.sections M).map (inc T)
  comm {U V} h :=
    ((R.sections M).comp (B.anti h) (inc U)).trans
      ((R.sections M).comp (inc V) (C.anti h)).symm

theorem translate (u : (B.chain R).Upper) (v : (C.chain R).Upper)
    (s : List (Tag n)) (T : Finset (Tag n)) :
    R.embed.map ((sectionChange R inc).onSlot T (Link.labels s)) ≫ (C.iso R v s T).hom =
      (B.iso R u s T).hom ≫ (H R.Big 0).map (((chainChange R inc).total s).app T) := by
  apply compare_change (B.link R) (C.link R) u v _ _ _ s T
  intro U
  change R.embed.map (R.transport (X:=B.atCorner U) (Y:=C.atCorner U)
      (L.expand_below (inc U))) ≫ (R.compare (C.atCorner U) 0).hom = _
  rw [R.mapped,assoc,assoc,Iso.inv_hom_id,comp_id]
  rfl

end Board

namespace Link
variable {J C : Type} [DecidableEq J] [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D] {X : Cube J D}
    {W : WideCube J C} {F : C ⥤ D} [PreservesFiniteColimits F]
    (e : Link W X F) (u : X.Upper) {s r : List J}

theorem labels_perm (p : s.Perm r) : labels s = labels r := by
  ext a
  simp only [labels_eq,List.mem_toFinset,p.mem_iff]

/-- A reordering preserves H⁰ canonically via the same quotient. -/
def reorder (p : s.Perm r) (T : Finset J) :
    (H D 0).obj (X.K s T) ≅ (H D 0).obj (X.K r T) :=
  ((e.compare u s).iso T).symm ≪≫
    F.mapIso (eqToIso (congrArg (W.slot T) (labels_perm p))) ≪≫
    (e.compare u r).iso T

theorem reorder_top (p : s.Perm r) (T : Finset J) :
    (H D 0).map (X.entry T s) ≫ (e.reorder u p T).hom = (H D 0).map (X.entry T r) := by
  have qp (P Q : Finset J) (a : P = Q) :
      W.proj T P ≫ (eqToIso (congrArg (W.slot T) a)).hom = W.proj T Q := by
    subst Q
    simp
  apply (cancel_epi (e.base T).hom).mp
  simp only [reorder,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  rw [← assoc,← (e.compare u s).spec,assoc,Iso.hom_inv_id_assoc,← assoc,
    ← F.map_comp,qp _ _ (labels_perm p),(e.compare u r).spec]

end Link
end SlotBridge
