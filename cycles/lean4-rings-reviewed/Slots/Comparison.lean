import Slots.Section
import Slots.Cube

/-! A natural H⁰ comparison for diagrams in an arbitrary abelian category,
with their section quotients in a possibly smaller abelian category. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset CochainComplex
open ATG.Cycle.Fine
namespace SlotBridge

variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]
  {D : Type*} [Category D] [Abelian D]

/-- Only the original corners of the cube enter this input. -/
structure Link (W : WideCube J C) (X : Cube J D) (F : C ⥤ D) where
  base : ∀ T, F.obj (W.W T) ≅ (H D 0).obj (X.obj T)
  comm : ∀ {T U} (h : T ⊆ U),
    F.map (W.up h) ≫ (base T).hom = (base U).hom ≫ (H D 0).map (X.up h)

variable {W : WideCube J C} {X : Cube J D} {F : C ⥤ D} [PreservesFiniteColimits F]
namespace Link

def labels : List J → Finset J
  | [] => ∅
  | a::s => insert a (labels s)

theorem labels_eq (s : List J) : labels s = s.toFinset := by
  induction s <;> simp_all [labels]

/-- The comparison is required to commute with the canonical map
from the top corner. This determines it uniquely. -/
structure Comparison (e : Link W X F) (s : List J) where
  iso : ∀ T, F.obj (W.slot T (labels s)) ≅ (H D 0).obj (X.K s T)
  spec : ∀ T, F.map (W.proj T (labels s)) ≫ (iso T).hom =
    (e.base T).hom ≫ (H D 0).map (X.entry T s)

namespace Comparison
variable {e : Link W X F} {s : List J} (v : Comparison e s) {T U : Finset J}

theorem unique (T : Finset J) (g : F.obj (W.slot T (labels s)) ⟶ (H D 0).obj (X.K s T))
    (h : F.map (W.proj T (labels s)) ≫ g =
      (e.base T).hom ≫ (H D 0).map (X.entry T s)) :
    g = (v.iso T).hom := by
  apply (cancel_epi (F.map (W.proj T (labels s)))).mp
  exact h.trans (v.spec T).symm

@[reassoc]
theorem natural (h : T ⊆ U) :
    F.map (descend W h (labels s)) ≫ (v.iso T).hom =
      (v.iso U).hom ≫ (H D 0).map ((X.total s).up h) := by
  apply (cancel_epi (F.map (W.proj U (labels s)))).mp
  rw [← assoc,← F.map_comp,descend_spec,F.map_comp,assoc,v.spec,
    ← assoc,e.comm,assoc,← Functor.map_comp,← X.entry_up,
    Functor.map_comp,← assoc,← v.spec,assoc]

@[reassoc]
theorem rise (T : Finset J) (a : J) :
    F.map (W.rise T (labels s) a) ≫ (v.iso T).hom =
      (v.iso (insert a T)).hom ≫ (H D 0).map ((X.total s).inc T a) :=
  v.natural (subset_insert a T)

def nil (e : Link W X F) : Comparison e [] where
  iso T := by
    haveI := empty_isIso W T
    exact F.mapIso (asIso (W.proj T ∅)).symm ≪≫ e.base T
  spec T := by
    haveI := empty_isIso W T
    change F.map (W.proj T ∅) ≫ F.map (inv (W.proj T ∅)) ≫ (e.base T).hom =
      (e.base T).hom ≫ (H D 0).map (𝟙 _)
    rw [← assoc,← F.map_comp,IsIso.hom_inv_id,CategoryTheory.Functor.map_id,id_comp,
      CategoryTheory.Functor.map_id,comp_id]

def cons (a : J) (u : X.Upper) : Comparison e (a::s) where
  iso T :=
    F.mapIso (W.nextIso T (labels s) a).symm ≪≫
    PreservesCokernel.iso F (W.rise T (labels s) a) ≪≫
    cokernel.mapIso _ _ (v.iso (insert a T)) (v.iso T) (v.rise T a) ≪≫
    coneIso ((X.total s).inc T a) 0 (X.upper_total u s _ _ (by decide))
  spec T := by
    simp only [labels, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      cokernel.mapIso_hom, Cube.entry]
    rw [← assoc,← F.map_comp,next_spec,F.map_comp,assoc,
      PreservesCokernel.π_iso_hom_assoc,cokernel.π_desc_assoc,assoc,
      coneIso_spec,← assoc,v.spec,assoc,← Functor.map_comp]

end Comparison

def compare (e : Link W X F) (u : X.Upper) : (s : List J) → Comparison e s
  | [] => Comparison.nil e
  | a::s => (compare e u s).cons a u

end Link
end SlotBridge
