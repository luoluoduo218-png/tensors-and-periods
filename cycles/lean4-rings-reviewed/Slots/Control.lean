import Slots.Tests

/-! A concrete negative control. The H⁰ quotient of all three lines
is zero, while the degree −1 object of their slot is the base line.
This example has no claim to satisfy the arithmetic frame axioms. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset CochainComplex
open scoped ZeroObject
namespace SlotBridge.Lines

variable {D : Type*} [Category D] [Abelian D] (P : D)

theorem origin_zero : IsZero ((H D 0).obj ((single D).obj (0 : D))) :=
  (isZero_zero D).of_iso ((HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) 0).app _)

theorem first_two : IsIso ((H D 0).map (((cube P).cut 0).inc ∅ 1)) := by
  apply pair_iso (cube P) (upper P) 0 1
  · exact origin_zero
  · exact pair_quotient (single D ⋙ H D 0) (biprod.inl : P ⟶ P ⊞ P) biprod.inr
      biprod.fst biprod.snd biprod.inl_snd biprod.inr_snd biprod.total

theorem bottom :
    IsIso ((H D 0).map ((cube P).entry (insert 2 ∅) [1,0])) :=
  under_pair (cube P) (upper P) 0 1 2 origin_zero origin_zero

theorem first_two_zero :
    IsZero ((H D 0).obj ((cube P).K [1,0] ∅)) := by
  haveI := first_two P
  exact top_zero (((cube P).cut 0).inc ∅ 1)
    ((cube P).upper_total (upper P) [0] _ 1 (by decide)) inferInstance

theorem first_two_neg :
    IsZero ((H D (-1)).obj ((cube P).K [1,0] ∅)) := by
  have m : Mono ((H D 0).map ((cube P).inc ∅ 0)) := all_mono P _
  haveI := first_two P
  exact neg_zero (((cube P).cut 0).inc ∅ 1)
    (neg_zero ((cube P).inc ∅ 0) (lower P _ _ (by decide)) m) inferInstance

theorem quotient_zero :
    IsZero ((H D 0).obj ((cube P).K [2,1,0] ∅)) :=
  cone_positive (((cube P).total [1,0]).inc ∅ 2) 0
    ((cube P).upper_total (upper P) [1,0] _ _ (by decide)) (first_two_zero P)

def negativeIso :
    (H D (-1)).obj ((cube P).K [2,1,0] ∅) ≅ P := by
  let f := ((cube P).total [1,0]).inc ∅ 2
  have h : (H D 0).map f = 0 := (first_two_zero P).eq_of_tgt _ _
  haveI := bottom P
  refine obstruction f (-1) (first_two_neg P) ≪≫ ?_
  change kernel ((H D 0).map f) ≅ P
  rw [h]
  exact kernelZeroIsoSource ≪≫
    (asIso ((H D 0).map ((cube P).entry (insert 2 ∅) [1,0]))).symm ≪≫
    (HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) 0).app P

/-- In particular the false strengthening to concentration of every
wide slot fails already for vector spaces over ℚ. -/
theorem rational_example :
    ∃ X : Cube (Fin 3) (ModuleCat.{0} ℚ), X.Upper ∧
      (∀ T j, j < 0 → IsZero ((H _ j).obj (X.obj T))) ∧
      (∀ T U, ∀ h : T ⊆ U, Mono ((H _ 0).map (X.up h))) ∧
      IsZero ((H _ (-1)).obj (X.K [1,0] ∅)) ∧
      IsZero ((H _ 0).obj (X.K [2,1,0] ∅)) ∧
      ¬ IsZero ((H _ (-1)).obj (X.K [2,1,0] ∅)) := by
  let A := ModuleCat.of ℚ ℚ
  refine ⟨cube A,upper A,lower A,fun _ _ h => all_mono A h,first_two_neg A,
    quotient_zero A,?_⟩
  intro h
  have z : IsZero A := h.of_iso (negativeIso A).symm
  have e : (𝟙 A : A ⟶ A) = 0 := z.eq_of_src _ _
  exact one_ne_zero (congrArg (fun f : A ⟶ A => f (1:ℚ)) e : (1:ℚ) = 0)

end SlotBridge.Lines
