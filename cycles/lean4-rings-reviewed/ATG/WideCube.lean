import ATG.Frame

/-! Construct the zero-degree slots of a wide diagram directly from
section objects and functorial increases. No double-slot squares or
path quotient maps are supplied. The set T records cuts subtracted
from the common top. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine

structure WideCube (J C : Type) [Category.{0} C] [Abelian C] where
  W : Finset J → C
  up : ∀ {T U}, T ⊆ U → (W U ⟶ W T)
  [mono : ∀ {T U} (h : T ⊆ U), Mono (up h)]
  ident : ∀ T, up (T := T) (Subset.refl T) = 𝟙 (W T)
  comp : ∀ {T U V} (a : T ⊆ U) (b : U ⊆ V), up b ≫ up a = up (a.trans b)

attribute [instance] WideCube.mono

namespace WideCube
variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]
variable (R : WideCube J C) (T U : Finset J) (j : J)

def inc : R.W (insert j T) ⟶ R.W T := R.up (subset_insert _ _)

instance inc_mono : Mono (R.inc T j) := by unfold inc; infer_instance

def image (i : J) : Subobject (R.W T) := Subobject.mk (R.inc T i)
def span := U.sup (R.image T)
abbrev slot := cokernel (R.span T U).arrow
abbrev proj := cokernel.π (R.span T U).arrow

theorem killed_inc (i : J) (hi : i ∈ U) : R.inc T i ≫ R.proj T U = 0 := by
  have z := killed (show R.image T i ≤ R.span T U from le_sup hi)
    (R.proj T U) (cokernel.condition _)
  rw [image] at z
  rw [← Subobject.underlyingIso_arrow (R.inc T i),Category.assoc,z,comp_zero]

theorem descends : (R.span (insert j T) U).arrow ≫ R.inc T j ≫ R.proj T U = 0 := by
  apply killed (B := kernelSubobject (R.inc T j ≫ R.proj T U)) _
    _ (kernelSubobject_arrow_comp _)
  apply Finset.sup_le
  intro i hi
  apply le_kernelSubobject
  rw [image,← Subobject.underlyingIso_hom_comp_eq_mk,Category.assoc]
  let k : insert i T ⊆ insert i (insert j T) := insert_subset_insert i (subset_insert _ _)
  have e : R.inc (insert j T) i ≫ R.inc T j = R.up k ≫ R.inc T i := by
    unfold inc
    rw [R.comp,R.comp]
  rw [← Category.assoc (R.inc _ _) (R.inc _ _),e,Category.assoc,R.killed_inc T U i hi,
    comp_zero,comp_zero]

def rise : R.slot (insert j T) U ⟶ R.slot T U :=
  cokernel.desc _ (R.inc T j ≫ R.proj T U) (R.descends T U j)

theorem natural : R.proj (insert j T) U ≫ R.rise T U j = R.inc T j ≫ R.proj T U :=
  cokernel.π_desc _ _ _

def branch : Branch (R.span T U) (R.image T j) where
  source := R.slot (insert j T) U
  π := (Subobject.underlyingIso (R.inc T j)).hom ≫ R.proj (insert j T) U
  f := R.rise T U j
  natural := by
    rw [Category.assoc,R.natural,← Category.assoc,Subobject.underlyingIso_hom_comp_eq_mk]
    rfl

def nextIso : cokernel (R.rise T U j) ≅ R.slot T (insert j U) :=
  (R.branch T U j).iso ≪≫ eqToIso (by
    change cokernel (R.span T U ⊔ R.image T j).arrow = cokernel (R.span T (insert j U)).arrow
    rw [span,span,Finset.sup_insert,sup_comm])

def emptyIso : R.slot T ∅ ≅ R.W T := by
  unfold slot span
  simp only [Finset.sup_empty,Subobject.bot_arrow]
  exact cokernelZeroIsoTarget

def square (u v : J) : Square (R.image T u) (R.image T v) (R.image T j) := by
  have h : R.span T {u,v} = R.image T u ⊔ R.image T v := by
    simp [span]
  exact {
    lower := R.slot (insert j T) {u,v}
    project := (R.branch T {u,v} j).π
    rise := R.rise T {u,v} j ≫ eqToHom (congrArg (fun s : Subobject (R.W T) => cokernel s.arrow) h)
    natural := by
      have e : R.proj T {u,v} ≫ eqToHom
          (congrArg (fun s : Subobject (R.W T) => cokernel s.arrow) h) =
            cokernel.π (R.image T u ⊔ R.image T v).arrow := by
        exact (show ∀ (a b : Subobject (R.W T)) (k : a=b), cokernel.π a.arrow ≫
          eqToHom (congrArg (fun s : Subobject (R.W T) => cokernel s.arrow) k) =
            cokernel.π b.arrow from by rintro a _ rfl; simp) _ _ h
      rw [← Category.assoc,show R.rise T {u,v} j = (R.branch T {u,v} j).f from rfl,
        (R.branch T {u,v} j).natural,Category.assoc]
      exact congrArg ((R.image T j).arrow ≫ ·) e.symm }

theorem square_vanish (u v : J) (h : R.rise T {u,v} j = 0) :
    (R.square T j u v).rise = 0 := by
  simp [square,h]

end WideCube
end ATG.Cycle.Fine
