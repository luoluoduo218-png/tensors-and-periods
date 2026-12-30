import Slots.Intrinsic

/-! Reindexing a slot of divisors by the fresh labels of a finite
cube. Every square below is an equality of cochain maps. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G} {n : ℕ}
    {D : Type*} [Category D] [Abelian D]

def cone_square {X Y U V : CochainComplex D ℤ} (f : X ⟶ Y) (g : U ⟶ V)
    (a : X ≅ U) (b : Y ≅ V) (w : f ≫ b.hom = a.hom ≫ g) :
    mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g _ _ w
  inv := mappingCone.map g f a.inv b.inv (by rw [Iso.eq_inv_comp,← assoc,← w,assoc,Iso.hom_inv_id,comp_id])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    exact (Twists.congr_map _ _ a.hom_inv_id b.hom_inv_id (w':=by rw [comp_id,id_comp])).trans
      (mappingCone.map_id _)
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    exact (Twists.congr_map _ _ a.inv_hom_id b.inv_hom_id (w':=by rw [comp_id,id_comp])).trans
      (mappingCone.map_id _)

def transport_le {X Y : Twist n S I} (e : X = Y) (A : Seam S G) : Below A X Y :=
  e ▸ Below.refl A X

def Twists.move (R : Twists n A I D) {X Y : Twist n S I} (e : X = Y) :
    R.obj X ≅ R.obj Y where
  hom := R.up (transport_le e A)
  inv := R.up (transport_le e.symm A)
  hom_inv_id := by rw [R.comp]; exact R.ident _
  inv_hom_id := by rw [R.comp]; exact R.ident _

structure Match (B : Board n A I) (X : Cube (Tag n) D) (R : Twists n A I D)
    (P : Finset (Tag n)) where
  iso : ∀ T, Disjoint T P → (X.obj T ≅ R.obj (B.corner T))
  comm : ∀ {T U} (h : T ⊆ U) (t : Disjoint T P) (u : Disjoint U P),
    X.up h ≫ (iso T t).hom = (iso U u).hom ≫ R.up (B.anti h)

namespace Match
variable {B : Board n A I} {X : Cube (Tag n) D} {R : Twists n A I D}
    {P T U : Finset (Tag n)} {a : Tag n} (v : Match B X R P)
    (F : Functions A) (fresh : a ∉ P) (ok : (B.part a).Effective A)

theorem away (h : Disjoint T (insert a P)) : a ∉ T :=
  (disjoint_insert_right.mp h).1

theorem lower (h : Disjoint T (insert a P)) : Disjoint T P :=
  (disjoint_insert_right.mp h).2

theorem shifted (ha : a ∉ P) (h : Disjoint T (insert a P)) :
    Disjoint (insert a T) P := disjoint_insert_left.mpr ⟨ha,lower h⟩

def source (ha : a ∉ P) (t : Disjoint T (insert a P)) :
    X.obj (insert a T) ≅ R.obj ((B.part a).lower (B.corner T)) :=
  v.iso _ (shifted ha t) ≪≫ R.move (B.step T a (away t))

theorem align (fresh : a ∉ P) (ok : (B.part a).Effective A) (t : Disjoint T (insert a P)) :
    X.inc T a ≫ (v.iso T (lower t)).hom =
      (v.source fresh t).hom ≫ R.step F ok (B.corner T) := by
  rw [Cube.inc,v.comm _ _ (shifted fresh t),source,Iso.trans_hom,assoc,Twists.move,Twists.step]
  simp only [R.comp]

theorem shift_comm (fresh : a ∉ P) (h : T ⊆ U) (t : Disjoint T (insert a P))
    (u : Disjoint U (insert a P)) :
    X.up (insert_subset_insert a h) ≫ (v.source fresh t).hom =
      (v.source fresh u).hom ≫ R.up (lower_below F (B.part a) (B.anti h)) := by
  rw [source,source,Iso.trans_hom,Iso.trans_hom,← assoc,v.comm _ _ (shifted fresh u)]
  simp only [assoc,Twists.move,R.comp]

def cut (fresh : a ∉ P) (ok : (B.part a).Effective A) :
    Match B (X.cut a) (R.cut F ok) (insert a P) where
  iso _ t := cone_square _ _ _ _ (v.align F fresh ok t)
  comm h t u := by
    simp only [Cube.cut,Twists.cut,cone_square,← mappingCone.map_comp]
    exact Twists.congr_map _ _ (v.shift_comm F fresh h t u) (v.comm h (lower t) (lower u))

end Match
end SlotBridge
