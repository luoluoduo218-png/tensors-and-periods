import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex
namespace SlotBridge

abbrev H (C : Type*) [Category C] [Abelian C] (i : ℤ) :=
  HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i

variable {C : Type*} [Category C] [Abelian C]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y)

/-! The three cohomology consequences of an actual mapping cone. Only
the last lemma uses a negative degree. In particular, the cokernel
description never assumes a regular list of cuts. -/

private abbrev HF (C : Type*) [Category C] [Abelian C] :=
  HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0

private abbrev factor (C : Type*) [Category C] [Abelian C] (j : ℤ) :=
  HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j

theorem cone_zero (j : ℤ) :
    (H C j).map f ≫ (H C j).map (mappingCone.inr f) = 0 := by
  have h := (HF C).homologySequence_comp _ (HomotopyCategory.mappingCone_triangleh_distinguished f) j
  let e := factor C j
  let D := HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) j
  have h' : D.map f ≫ D.map (mappingCone.inr f) = 0 := h
  apply (cancel_epi (e.hom.app X)).mp
  rw [← assoc, ← e.hom.naturality, assoc, ← e.hom.naturality,
    ← assoc, show D.map f ≫ D.map (mappingCone.inr f) = 0 from h', zero_comp, comp_zero]

theorem cone_exact (j : ℤ) :
    (ShortComplex.mk _ _ (cone_zero f j)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((HF C).homologySequence_exact₂ _ (HomotopyCategory.mappingCone_triangleh_distinguished f) j)
  exact ShortComplex.isoMk ((factor C j).app X) ((factor C j).app Y)
    ((factor C j).app (mappingCone f)) ((factor C j).hom.naturality f).symm
    ((factor C j).hom.naturality (mappingCone.inr f)).symm

theorem cone_epi (j : ℤ) (z : IsZero ((H C (j+1)).obj X)) :
    Epi ((H C j).map (mappingCone.inr f)) := by
  have h := ((HF C).homologySequence_epi_shift_map_mor₂_iff _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) j (j+1) rfl).mpr
    ((z.of_iso ((factor C (j+1)).app X)).eq_of_tgt _ _)
  unfold H
  rw [← NatIso.naturality_1 (factor C j) (mappingCone.inr f)]
  haveI : Epi ((HomotopyCategory.quotient C _ ⋙
    HomotopyCategory.homologyFunctor C _ j).map (mappingCone.inr f)) := h
  infer_instance

theorem cone_positive (j : ℤ) (z : IsZero ((H C (j+1)).obj X))
    (w : IsZero ((H C j).obj Y)) : IsZero ((H C j).obj (mappingCone f)) := by
  haveI := cone_epi f j z
  exact IsZero.of_epi ((H C j).map (mappingCone.inr f)) w

def coneIso (j : ℤ) (z : IsZero ((H C (j+1)).obj X)) :
    cokernel ((H C j).map f) ≅ (H C j).obj (mappingCone f) := by
  let p := cokernel.desc _ _ (cone_zero f j)
  haveI : Mono p := (ShortComplex.exact_iff_mono_cokernel_desc _).mp (cone_exact f j)
  haveI : Epi (cokernel.π ((H C j).map f) ≫ p) := by
    unfold p
    rw [cokernel.π_desc]
    exact cone_epi _ _ z
  haveI : Epi p := epi_of_epi (cokernel.π ((H C j).map f)) p
  haveI := isIso_of_mono_of_epi p
  exact asIso p

@[reassoc]
theorem coneIso_spec (j : ℤ) (z : IsZero ((H C (j+1)).obj X)) :
    cokernel.π ((H C j).map f) ≫ (coneIso f j z).hom = (H C j).map (mappingCone.inr f) :=
  cokernel.π_desc _ _ (cone_zero f j)

theorem mono_of_cone (j : ℤ) (z : IsZero ((H C (j-1)).obj (mappingCone f))) :
    Mono ((H C j).map f) := by
  have h := ((HF C).homologySequence_mono_shift_map_mor₁_iff _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) (j-1) j (by omega)).mpr
    ((z.of_iso ((factor C (j-1)).app (mappingCone f))).eq_of_src _ _)
  unfold H
  rw [← NatIso.naturality_1 (factor C j) f]
  haveI : Mono ((HomotopyCategory.quotient C _ ⋙
    HomotopyCategory.homologyFunctor C _ j).map f) := h
  infer_instance

end SlotBridge
