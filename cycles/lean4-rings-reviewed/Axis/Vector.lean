import Axis.Slot
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Slots.Tests
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! A small abelian category of finite dimensional vector spaces over ℚ.
Used solely for the diagnostic examples. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

abbrev space (n : ℕ) := ModuleCat.of ℚ (Fin n → ℚ)
abbrev Obj := InducedCategory (ModuleCat ℚ) space
abbrev inc : Obj ⥤ ModuleCat ℚ := inducedFunctor space

instance finite (i : Obj) : FiniteDimensional ℚ (inc.obj i) :=
  inferInstanceAs (FiniteDimensional ℚ (Fin (show ℕ from i) → ℚ))

def standard (X : ModuleCat.{0} ℚ) [FiniteDimensional ℚ X] :
    inc.obj (Module.finrank ℚ X) ≅ X :=
  (Module.finBasis ℚ X).equivFun.symm.toModuleIso

variable {J : Type} [SmallCategory J] [FinCategory J]

instance create (F : J ⥤ Obj) : CreatesLimit F inc := by
  haveI : ∀ j, FiniteDimensional ℚ ((F ⋙ inc).obj j) := fun j => finite (F.obj j)
  haveI : FiniteDimensional ℚ (limit (F ⋙ inc) : ModuleCat ℚ) :=
    FiniteDimensional.of_injective (limitSubobjectProduct (F ⋙ inc)).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact createsLimitOfFullyFaithfulOfIso _ (standard _)

instance cocreate (F : J ⥤ Obj) : CreatesColimit F inc := by
  haveI : ∀ j, FiniteDimensional ℚ ((F ⋙ inc).obj j) := fun j => finite (F.obj j)
  let objs := fun j => (F ⋙ inc).obj j
  haveI : HasBiproduct objs := HasBiproduct.of_hasProduct objs
  let e := (biproduct.isoProduct objs).symm ≪≫ biproduct.isoCoproduct objs
  let arrow := e.hom ≫ colimitQuotientCoproduct (F ⋙ inc)
  haveI : FiniteDimensional ℚ (colimit (F ⋙ inc) : ModuleCat ℚ) :=
    FiniteDimensional.of_surjective arrow.hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact createsColimitOfFullyFaithfulOfIso _ (standard _)

instance lims : HasFiniteLimits Obj where
  out _ _ _ := ⟨fun F => hasLimit_of_created F inc⟩

instance colims : HasFiniteColimits Obj where
  out _ _ _ := ⟨fun F => hasColimit_of_created F inc⟩

instance left : PreservesFiniteLimits inc where
  preservesFiniteLimits _ _ _ := ⟨fun {K} =>
    preservesLimit_of_createsLimit_and_hasLimit K inc⟩

instance right : PreservesFiniteColimits inc where
  preservesFiniteColimits _ _ _ := ⟨fun {K} =>
    preservesColimit_of_createsColimit_and_hasColimit K inc⟩

instance ab : Abelian Obj := by
  have : ∀ {X Y : Obj} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    suffices h : IsIso (inc.map (Abelian.coimageImageComparison f)) by
      exact isIso_of_reflects_iso _ inc
    rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso inc f).hom]
    infer_instance
  apply Abelian.ofCoimageImageComparisonIsIso

end RimEuler.Vector
