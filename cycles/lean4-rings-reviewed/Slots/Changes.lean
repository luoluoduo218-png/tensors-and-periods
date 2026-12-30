import Slots.Comparison

/-! Naturality across *different* cubes. A map of diagrams need
not be an inclusion of backgrounds in the same larger diagram. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle.Fine

namespace SlotBridge
variable {J C : Type} [DecidableEq J] [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D]

structure Change (X Y : Cube J D) where
  app : ∀ T, X.obj T ⟶ Y.obj T
  comm : ∀ {U V} (h : U ⊆ V), X.up h ≫ app U = app V ≫ Y.up h

namespace Change
variable {X Y Z : Cube J D} (t : Change X Y)

def cut (a : J) : Change (X.cut a) (Y.cut a) where
  app T := mappingCone.map _ _ (t.app (insert a T)) (t.app T) (t.comm (subset_insert a T))
  comm {U V} h := by
    simp only [Cube.cut,← mappingCone.map_comp]
    have e₁ := t.comm (insert_subset_insert a h)
    have e₂ := t.comm h
    congr 1

def total : (s : List J) → Change (X.total s) (Y.total s)
  | [] => t
  | a::s => (total s).cut a

@[reassoc]
theorem entry (s : List J) (T : Finset J) :
    X.entry T s ≫ (t.total s).app T = t.app T ≫ Y.entry T s := by
  induction s with
  | nil => simp [Cube.entry,total]
  | cons a s ih =>
    have e : mappingCone.inr ((X.total s).inc T a) ≫ (t.total (a::s)).app T =
        (t.total s).app T ≫ mappingCone.inr ((Y.total s).inc T a) :=
      (mappingCone.triangleMap _ _ _ _ ((t.total s).comm (subset_insert a T))).comm₂
    rw [Cube.entry,Cube.entry,assoc,e,← assoc,ih,assoc]

end Change

structure SmallChange (W V : WideCube J C) where
  app : ∀ T, W.W T ⟶ V.W T
  comm : ∀ {U U'} (h : U ⊆ U'), W.up h ≫ app U = app U' ≫ V.up h

namespace SmallChange
variable {W V Z : WideCube J C} (t : SmallChange W V)

def onSlot (T P : Finset J) : W.slot T P ⟶ V.slot T P :=
  cokernel.desc _ (t.app T ≫ V.proj T P) (by
    apply killed (B := kernelSubobject (t.app T ≫ V.proj T P)) _ _ (kernelSubobject_arrow_comp _)
    apply Finset.sup_le
    intro i hi
    apply le_kernelSubobject
    rw [WideCube.image,← Subobject.underlyingIso_hom_comp_eq_mk,assoc]
    have h : W.inc T i ≫ t.app T = t.app (insert i T) ≫ V.inc T i := t.comm _
    rw [← assoc (W.inc T i),h,assoc,V.killed_inc _ _ i hi,comp_zero,comp_zero])

@[reassoc]
theorem slot_spec (T P : Finset J) :
    W.proj T P ≫ t.onSlot T P = t.app T ≫ V.proj T P :=
  cokernel.π_desc _ _ _

def ident (W : WideCube J C) : SmallChange W W where
  app _ := 𝟙 _
  comm _ := by simp

def comp (r : SmallChange V Z) : SmallChange W Z where
  app U := t.app U ≫ r.app U
  comm h := by rw [← assoc,t.comm,assoc,r.comm,assoc]

theorem onSlot_id (T P : Finset J) : (ident W).onSlot T P = 𝟙 _ := by
  apply (cancel_epi (W.proj T P)).mp
  rw [slot_spec]
  simp [ident]

theorem onSlot_comp (r : SmallChange V Z) (T P : Finset J) :
    (t.comp r).onSlot T P = t.onSlot T P ≫ r.onSlot T P := by
  apply (cancel_epi (W.proj T P)).mp
  rw [slot_spec,slot_spec_assoc,slot_spec]
  simp [comp]

theorem natural (P : Finset J) {T U : Finset J} (h : T ⊆ U) :
    descend W h P ≫ t.onSlot T P = t.onSlot U P ≫ descend V h P := by
  apply (cancel_epi (W.proj U P)).mp
  rw [descend_spec_assoc,slot_spec,slot_spec_assoc,descend_spec,← assoc,t.comm,assoc]

end SmallChange

theorem compare_change {X Y : Cube J D} {W V : WideCube J C} {F : C ⥤ D}
    [PreservesFiniteColimits F] (e : Link W X F) (e' : Link V Y F) (u : X.Upper) (w : Y.Upper)
    (t : SmallChange W V) (r : Change X Y)
    (c : ∀ T, F.map (t.app T) ≫ (e'.base T).hom = (e.base T).hom ≫ (H D 0).map (r.app T))
    (s : List J) (T : Finset J) :
    F.map (t.onSlot T (Link.labels s)) ≫ ((e'.compare w s).iso T).hom =
      ((e.compare u s).iso T).hom ≫ (H D 0).map ((r.total s).app T) := by
  apply (cancel_epi (F.map (W.proj T (Link.labels s)))).mp
  rw [← assoc,← F.map_comp,t.slot_spec,F.map_comp,assoc,(e'.compare w s).spec,
    ← assoc,c,assoc,← Functor.map_comp,← r.entry,Functor.map_comp,← assoc,
    ← (e.compare u s).spec,assoc]

end SlotBridge
