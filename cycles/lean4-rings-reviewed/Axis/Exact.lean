import Mathlib.CategoryTheory.Abelian.Exact
import ATG.Quotient

/-! An exact five-term segment in the ambient category, measured in
the small abelian length category. No extension-closure assumption. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits ATG.Cycle.Fine
namespace RimEuler

variable {C : Type} [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
    {A B E U V : C} {X Y Z : D}

/-- A choice of finite representative of an ambient object. -/
structure Rep (F : C ⥤ D) (X : D) where
  small : C
  iso : F.obj small ≅ X

namespace Rep

variable (a : Rep F X) (b : Rep F Y) (c : Rep F Z)

def along {Y : D} (e : X ≅ Y) : Rep F Y := ⟨a.small, a.iso ≪≫ e⟩

variable [F.Full] [F.Faithful]

def pull (f : X ⟶ Y) : a.small ⟶ b.small :=
  F.preimage (a.iso.hom ≫ f ≫ b.iso.inv)

omit [Abelian C] [Abelian D] [F.Faithful] in
@[reassoc] theorem push (f : X ⟶ Y) :
    F.map (pull a b f) ≫ b.iso.hom = a.iso.hom ≫ f := by
  simp [pull]

omit [Abelian C] [Abelian D] in
theorem mono (f : X ⟶ Y) [Mono f] : Mono (pull a b f) := by
  apply F.mono_of_mono_map
  rw [pull,F.map_preimage]
  infer_instance

variable [F.PreservesZeroMorphisms]

theorem descend {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) :
    ∃ p : pull a b f ≫ pull b c g = 0,
      (ShortComplex.mk (pull a b f) (pull b c g) p).Exact := by
  have p : pull a b f ≫ pull b c g = 0 := by
    apply F.map_injective
    simp [pull,reassoc_of% w]
  refine ⟨p,F.reflects_exact_of_faithful _ ?_⟩
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk a.iso b.iso c.iso ?_ ?_).symm h
  · exact (push a b f).symm
  · exact (push b c g).symm

end Rep

/-- The two exact triples on either side of the middle map identify
a cokernel with the kernel two places further along the sequence. -/
def skip {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ U}
    {p : f ≫ g = 0} {q : g ≫ h = 0}
    (a : (ShortComplex.mk f g p).Exact) (b : (ShortComplex.mk g h q).Exact) :
    cokernel f ≅ kernel h :=
  let i : cokernel f ≅ Limits.image g :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso a.isColimitImage
  let j : kernel h ≅ Limits.image g :=
    (kernelIsKernel h).conePointUniqueUpToIso b.isLimitImage'
  i ≪≫ j.symm

/-- Length of the middle object. Higher maps need not be monic. -/
theorem five (l : Length C) {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ U} {k : U ⟶ V}
    {p : f ≫ g = 0} {q : g ≫ h = 0} {r : h ≫ k = 0}
    (a : (ShortComplex.mk f g p).Exact) (b : (ShortComplex.mk g h q).Exact)
    (c : (ShortComplex.mk h k r).Exact) :
    l.val E = l.val B - l.val A + l.val (kernel f) + l.val (kernel k) := by
  have e : cokernel f ≅ cokernel (kernel.ι g) :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso a.isColimitCoimage
  have z : l.val (cokernel f) = l.val B - l.val (kernel g) :=
    (l.iso e).trans (l.quotient (kernel.ι g))
  have y : l.val (cokernel g) = l.val (kernel k) := l.iso (skip b c)
  linarith [l.exact f,l.exact g]

end RimEuler
