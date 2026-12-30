import ATG.WideCube
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The precise quotient used in the cycle proof. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset
open ATG.Cycle.Fine
namespace SlotBridge

variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]
    (W : WideCube J C) (T U : Finset J)

private theorem quotient_cast {D : C} (a b : Subobject D) (e : a = b) :
    cokernel.π a.arrow ≫ eqToHom (congrArg (fun x : Subobject D => cokernel x.arrow) e) =
      cokernel.π b.arrow := by
  subst b
  simp

theorem empty_isIso : IsIso (W.proj T ∅) := by
  have e : (W.span T ∅).arrow = 0 := by simp [WideCube.span]
  exact (show ∀ {X Y : C} (f : X ⟶ Y), f = 0 → IsIso (cokernel.π f) from by
    rintro _ _ f rfl
    exact cokernel.π_of_zero _ _) _ e

@[reassoc]
theorem next_spec (j : J) : W.proj T (insert j U) ≫ (W.nextIso T U j).inv =
    W.proj T U ≫ cokernel.π (W.rise T U j) := by
  have e : W.span T (insert j U) = W.span T U ⊔ W.image T j := by
    rw [WideCube.span,WideCube.span,Finset.sup_insert,sup_comm]
  change W.proj T (insert j U) ≫
    eqToHom (congrArg (fun x : Subobject (W.W T) => cokernel x.arrow) e) ≫
    (W.branch T U j).fromJoin = _
  rw [← assoc, quotient_cast, Branch.fromJoin, cokernel.π_desc]
  rfl
  exact e

section
variable {T U V : Finset J}

/-- Every inclusion between corners induces a map of their quotients. -/
def descend (h : T ⊆ U) (P : Finset J) : W.slot U P ⟶ W.slot T P :=
  cokernel.desc _ (W.up h ≫ W.proj T P) (by
    apply killed (B := kernelSubobject (W.up h ≫ W.proj T P)) _ _ (kernelSubobject_arrow_comp _)
    apply Finset.sup_le
    intro i hi
    apply le_kernelSubobject
    rw [WideCube.image, ← Subobject.underlyingIso_hom_comp_eq_mk, assoc]
    have e : W.inc U i ≫ W.up h = W.up (insert_subset_insert i h) ≫ W.inc T i := by
      unfold WideCube.inc
      rw [W.comp,W.comp]
    rw [← assoc (W.inc U i),e,assoc,W.killed_inc _ _ i hi,comp_zero,comp_zero])

@[reassoc]
theorem descend_spec (h : T ⊆ U) (P : Finset J) :
    W.proj U P ≫ descend W h P = W.up h ≫ W.proj T P :=
  cokernel.π_desc _ _ _

theorem descend_id (P : Finset J) :
    descend W (Subset.refl T) P = 𝟙 _ := by
  apply (cancel_epi (W.proj T P)).mp
  rw [descend_spec, W.ident, id_comp, comp_id]

theorem descend_comp (h : T ⊆ U) (k : U ⊆ V) (P : Finset J) :
    descend W k P ≫ descend W h P = descend W (h.trans k) P := by
  apply (cancel_epi (W.proj V P)).mp
  rw [descend_spec_assoc,descend_spec,← assoc,W.comp,descend_spec]

theorem descend_inc (P : Finset J) (j : J) :
    descend W (subset_insert j T) P = W.rise T P j := rfl

/-- A cut already subtracted at this corner is the identity in the
finite cube. It cannot be counted twice as an arithmetic cut. -/
theorem overlap_zero (P : Finset J) {i : J} (hi : i ∈ T) (hp : i ∈ P) :
    IsZero (W.slot T P) := by
  have z := W.killed_inc T P i hp
  have m : IsIso (W.inc T i) := by
    apply (show ∀ (U : Finset J) (h : T ⊆ U), U = T → IsIso (W.up h) from ?_)
      (insert i T) (subset_insert i T) (insert_eq_of_mem hi)
    rintro _ _ rfl
    rw [W.ident]
    infer_instance
  have e : W.proj T P = 0 := by
    apply (cancel_epi (W.inc T i)).mp
    rw [z,comp_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (W.proj T P)).mp
  rw [e,zero_comp,zero_comp]
end
end SlotBridge
