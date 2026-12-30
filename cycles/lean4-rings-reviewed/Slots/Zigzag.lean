import Slots.Truncate
import Slots.Closing
import Slots.Translate

/-! A genuine natural comparison at the cochain level. The first leg
of the zigzag is a quasi-isomorphism for a wide cube. The second is
one for forests, and for a closed path exactly when the kernel vanishes. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

namespace Link
variable {J C : Type} [DecidableEq J] [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D] {X : Cube J D}
    {W : WideCube J C} {F : C ⥤ D} [PreservesFiniteColimits F]
    (e : Link W X F) (u : X.Upper) (s : List J)

def project (T : Finset J) :
    Truncate.τ (X.K s T) ⟶ (Truncate.atZero D).obj (F.obj (W.slot T (labels s))) :=
  Truncate.right _ ((e.compare u s).iso T).symm

include u in
theorem left_quasi (T : Finset J) : QuasiIso (Truncate.left (X.K s T)) :=
  Truncate.left_quasi _ (X.upper_total u s T)

theorem project_iff (T : Finset J) :
    QuasiIso (e.project u s T) ↔ ∀ j : ℤ, j < 0 → IsZero ((H D j).obj (X.K s T)) :=
  Truncate.right_quasi_iff _ _ (X.upper_total u s T)

theorem project_natural {T U : Finset J} (h : T ⊆ U) :
    Truncate.map ((X.total s).up h) ≫ e.project u s T =
      e.project u s U ≫ (Truncate.atZero D).map (F.map (descend W h (labels s))) := by
  apply Truncate.natural
  let v := e.compare u s
  apply (cancel_epi (v.iso U).hom).mp
  rw [Iso.symm_hom,Iso.symm_hom,← assoc,← v.natural,assoc,Iso.hom_inv_id,
    comp_id,Iso.hom_inv_id_assoc]

theorem project_change {Y : Cube J D} {V : WideCube J C} (e' : Link V Y F) (u' : Y.Upper)
    (t : SmallChange W V) (r : Change X Y)
    (c : ∀ T, F.map (t.app T) ≫ (e'.base T).hom = (e.base T).hom ≫ (H D 0).map (r.app T))
    (T : Finset J) :
    Truncate.map ((r.total s).app T) ≫ e'.project u' s T =
      e.project u s T ≫ (Truncate.atZero D).map (F.map (t.onSlot T (labels s))) := by
  apply Truncate.natural
  apply (cancel_epi ((e.compare u s).iso T).hom).mp
  rw [Iso.symm_hom,Iso.symm_hom,← assoc,← compare_change e e' u u' t r c s T,
    assoc,Iso.hom_inv_id,comp_id,Iso.hom_inv_id_assoc]

end Link

namespace Frame
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {n : ℕ} {A : Seam S G} {L : Level G} {M : ℝ} {R : Complexes n A L}
    (fr : SlotBridge.Frame R) (Q : Board n A (L.At M))
    (upper : (Q.chain R).Upper)

include fr in
theorem forest_comparison (T : Finset (Tag n)) (s : List (Tag n))
    (nd : s.Nodup) (clean : Disjoint T (Link.labels s)) (f : Piece.Forest A (s.map Q.part)) :
    QuasiIso (Truncate.left ((Q.chain R).K s T)) ∧
      QuasiIso ((Q.link R).project upper s T) :=
  ⟨Link.left_quasi upper s T, ((Q.link R).project_iff upper s T).mpr
    (fr.forest Q T s nd clean f)⟩

include fr in
theorem closed_comparison_iff (bare : Piece.Forest A ((pathList n (n+2)).map Q.part)) :
    QuasiIso ((Q.link R).project upper (finishing n false) ∅) ↔
      Mono ((Q.small R).rise ∅ (edges (edgeTag n) (n+2)) (lastTag n false)) := by
  rw [Link.project_iff,fr.closure_criterion Q bare upper]
  refine ⟨fun h => h (-1) (by decide),?_⟩
  intro h j hj
  by_cases m : j = -1
  · subst j; exact h
  exact fr.closed_range Q bare upper _ (Or.inl (by omega))

end Frame
end SlotBridge
