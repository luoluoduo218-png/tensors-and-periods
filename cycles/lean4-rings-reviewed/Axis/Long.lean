import Axis.Exact
import Slots.Cone

/-! Pull the genuine homology sequence of a mapping cone to finite
representatives. The connecting morphism is the triangle boundary. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex ATG.Cycle.Fine SlotBridge
namespace RimEuler

variable {C : Type} [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
    {X Y : CochainComplex D ℤ}

abbrev FiniteH (F : C ⥤ D) (X : CochainComplex D ℤ) :=
  ∀ j : ℤ, Rep F ((H D j).obj X)

abbrev hf (D : Type*) [Category D] [Abelian D] :=
  HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
abbrev fac (D : Type*) [Category D] [Abelian D] (j : ℤ) :=
  HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) j

def fromH (a : FiniteH F X) (j : ℤ) :=
  (a j).along ((fac D j).app X).symm

variable [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    (l : Length C) (f : X ⟶ Y) (a : FiniteH F X) (b : FiniteH F Y)
    (c : FiniteH F (mappingCone f))

def loss (j : ℤ) :=
  l.val (kernel (Rep.pull (fromH a j) (fromH b j)
    (((hf D).shift j).map (mappingCone.triangleh f).mor₁)))

omit [F.PreservesZeroMorphisms] in
theorem loss_zero (j : ℤ) (h : Mono ((H D j).map f)) :
    loss l f a b j = 0 := by
  haveI : Mono (((hf D).shift j).map (mappingCone.triangleh f).mor₁) := by
    have e := (fac D j).hom.naturality f
    exact mono_of_mono_fac e
  haveI := Rep.mono (fromH a j) (fromH b j)
    (((hf D).shift j).map (mappingCone.triangleh f).mor₁)
  exact l.noLoss _

theorem component (j : ℤ) :
    l.val (c j).small = l.val (b j).small - l.val (a j).small +
      loss l f a b j + loss l f a b (j+1) := by
  let T := mappingCone.triangleh f
  have d := HomotopyCategory.mappingCone_triangleh_distinguished f
  obtain ⟨_,p⟩ := Rep.descend (fromH a j) (fromH b j) (fromH c j)
    ((hf D).homologySequence_exact₂ T d j)
  obtain ⟨_,q⟩ := Rep.descend (fromH b j) (fromH c j) (fromH a (j+1))
    ((hf D).homologySequence_exact₃ T d j (j+1) rfl)
  obtain ⟨_,r⟩ := Rep.descend (fromH c j) (fromH a (j+1)) (fromH b (j+1))
    ((hf D).homologySequence_exact₁ T d j (j+1) rfl)
  exact five l p q r

end RimEuler
