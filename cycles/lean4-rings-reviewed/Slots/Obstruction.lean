import Slots.Transfer

/-! The price of closing a path. The H⁰ identification does not
erase the extra H⁻¹. Negative cohomology is identified with an actual
kernel when the preceding list has vanishing in that degree. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex ATG.Cycle.Fine

namespace SlotBridge

variable {D : Type*} [Category D] [Abelian D]

private abbrev homol (D : Type*) [Category D] [Abelian D] :=
  HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0
private abbrev fac (D : Type*) [Category D] [Abelian D] (j : ℤ) :=
  HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) j

private def kerExact {S : ShortComplex D} (e : S.Exact) (m : Mono S.f) : S.X₁ ≅ kernel S.g :=
  e.fIsKernel.conePointUniqueUpToIso (limit.isLimit (parallelPair S.g 0))

def obstruction {X Y : CochainComplex D ℤ} (f : X ⟶ Y) (j : ℤ)
    (z : IsZero ((H D j).obj Y)) :
    (H D j).obj (mappingCone f) ≅ kernel ((H D (j+1)).map f) := by
  have h := HomotopyCategory.mappingCone_triangleh_distinguished f
  have e := (homol D).homologySequence_exact₁ _ h j (j+1) rfl
  have m := ((homol D).homologySequence_exact₃ _ h j (j+1) rfl).mono_g_iff.mpr
    ((z.of_iso ((fac D j).app Y)).eq_of_src _ _)
  exact ((fac D j).app (mappingCone f)).symm ≪≫ kerExact e m ≪≫
    kernel.mapIso _ _ ((fac D (j+1)).app X) ((fac D (j+1)).app Y)
      ((fac D (j+1)).hom.naturality f)

theorem cone_below {X Y : CochainComplex D ℤ} (f : X ⟶ Y) (j : ℤ)
    (y : IsZero ((H D j).obj Y)) (x : IsZero ((H D (j+1)).obj X)) :
    IsZero ((H D j).obj (mappingCone f)) :=
  (IsZero.of_mono (kernel.ι ((H D (j+1)).map f)) x).of_iso (obstruction f j y)

namespace Link
variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]
  {W : WideCube J C} {X : Cube J D} {F : C ⥤ D}
  [PreservesFiniteColimits F] [PreservesFiniteLimits F]
  (e : Link W X F) (u : X.Upper) (s : List J) (T : Finset J) (a : J)

def kernelIso (z : IsZero ((H D (-1)).obj (X.K s T))) :
    F.obj (kernel (W.rise T (labels s) a)) ≅ (H D (-1)).obj (X.K (a::s) T) :=
  let v := e.compare u s
  PreservesKernel.iso F _ ≪≫ kernel.mapIso _ _ (v.iso (insert a T)) (v.iso T) (v.rise T a) ≪≫
    (obstruction ((X.total s).inc T a) (-1) z).symm

include e u in
theorem obstruction_iff [F.Faithful] (z : IsZero ((H D (-1)).obj (X.K s T))) :
    Mono (W.rise T (labels s) a) ↔ IsZero ((H D (-1)).obj (X.K (a::s) T)) := by
  refine ⟨fun m => ?_, e.rise_mono u s T a⟩
  apply IsZero.of_iso _ (e.kernelIso u s T a z).symm
  let f := W.rise T (labels s) a
  haveI : Mono f := m
  have h : IsZero (kernel f) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (kernel.ι f)).mp
    rw [kernel.ι_of_mono,comp_zero,comp_zero]
  exact F.map_isZero h

end Link
end SlotBridge
