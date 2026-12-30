import Slots.Obstruction
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! A diagnostic cube in any abelian category. Its three lines
are (x,0), (0,x), (x,x), with zero pairwise intersections.
This tests the cone calculation, not an arithmetic frame. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
namespace SlotBridge.Lines

inductive Cell where
  | plane | left | right | diagonal | origin
  deriving DecidableEq

open Cell
open scoped ZeroObject

def face (T : Finset (Fin 3)) : Cell :=
  if 0 ∈ T then if 1 ∈ T ∨ 2 ∈ T then origin else left
  else if 1 ∈ T then if 2 ∈ T then origin else right
  else if 2 ∈ T then diagonal else plane

def related (x y : Cell) := x = origin ∨ y = plane ∨ x = y

theorem comparable {T U : Finset (Fin 3)} (h : T ⊆ U) : related (face U) (face T) := by
  have h₀ : (0 : Fin 3) ∈ T → 0 ∈ U := @h 0
  have h₁ : (1 : Fin 3) ∈ T → 1 ∈ U := @h 1
  have h₂ : (2 : Fin 3) ∈ T → 2 ∈ U := @h 2
  by_cases a : (0 : Fin 3) ∈ T <;> by_cases b : (1 : Fin 3) ∈ T <;>
    by_cases c : (2 : Fin 3) ∈ T <;> simp_all [face,related] <;> (try split_ifs) <;> tauto

variable {D : Type*} [Category D] [Abelian D] (P : D)

def obj : Cell → D
  | .plane => P ⊞ P
  | .origin => 0
  | _ => P

def arr : (x y : Cell) → (obj P x ⟶ obj P y)
  | .left, .plane => biprod.inl
  | .right, .plane => biprod.inr
  | .diagonal, .plane => biprod.inl + biprod.inr
  | .plane, .plane => 𝟙 _
  | .left, .left => 𝟙 _
  | .right, .right => 𝟙 _
  | .diagonal, .diagonal => 𝟙 _
  | _, _ => 0

theorem arr_id (x : Cell) : arr P x x = 𝟙 _ := by
  cases x <;> first | rfl | exact (isZero_zero D).eq_of_src _ _

theorem arr_comp (x y z : Cell) (a : related x y) (b : related y z) :
    arr P x y ≫ arr P y z = arr P x z := by
  rcases a with rfl|rfl|rfl
  · exact (isZero_zero D).eq_of_src _ _
  · rcases b with h|rfl|rfl
    · cases h
    · rw [arr_id,comp_id]
    · rw [arr_id,comp_id]
  · rw [arr_id,id_comp]

theorem arr_mono (x y : Cell) (a : related x y) : Mono (arr P x y) := by
  rcases a with rfl|rfl|rfl
  · exact (isZero_zero D).mono _
  · cases x with
    | origin => exact (isZero_zero D).mono _
    | plane => rw [arr_id]; infer_instance
    | left => exact inferInstanceAs (Mono (biprod.inl : P ⟶ P ⊞ P))
    | right => exact inferInstanceAs (Mono (biprod.inr : P ⟶ P ⊞ P))
    | diagonal =>
      haveI : Mono (arr P diagonal plane ≫ (biprod.fst : P ⊞ P ⟶ P)) := by
        change Mono (((biprod.inl : P ⟶ P ⊞ P) + (biprod.inr : P ⟶ P ⊞ P)) ≫ (biprod.fst : P ⊞ P ⟶ P))
        rw [Preadditive.add_comp,biprod.inl_fst,biprod.inr_fst,add_zero]
        infer_instance
      exact mono_of_mono _ (biprod.fst : P ⊞ P ⟶ P)
  · rw [arr_id]; infer_instance

abbrev single (D : Type*) [Category D] [Abelian D] :=
  HomologicalComplex.single D (ComplexShape.up ℤ) 0

def cube : Cube (Fin 3) D where
  obj T := (single D).obj (obj P (face T))
  up {T U} _ := (single D).map (arr P (face U) (face T))
  ident T := by rw [arr_id,CategoryTheory.Functor.map_id]
  comp {T U V} h k := by
    rw [← Functor.map_comp,arr_comp P _ _ _ (comparable k) (comparable h)]

theorem upper : (cube P).Upper :=
  fun T j hj => HomologicalComplex.isZero_single_obj_homology _ 0 (obj P (face T)) j (ne_of_gt hj)

theorem lower (T : Finset (Fin 3)) (j : ℤ) (hj : j < 0) :
    IsZero ((H D j).obj ((cube P).obj T)) :=
  HomologicalComplex.isZero_single_obj_homology _ 0 _ j hj.ne

theorem all_mono {T U : Finset (Fin 3)} (h : T ⊆ U) :
    Mono ((H D 0).map ((cube P).up h)) := by
  let e := HomologicalComplex.homologyFunctorSingleIso D (ComplexShape.up ℤ) 0
  haveI := arr_mono P _ _ (comparable h)
  change Mono ((single D ⋙ H D 0).map (arr P (face U) (face T)))
  rw [← NatIso.naturality_2 e]
  infer_instance

end SlotBridge.Lines
