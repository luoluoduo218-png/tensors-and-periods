import Axis.Constant

/-! Actual zero arrows from a rational line in degree r to the zero
complex, witnessing both endpoint errors in a truncated Euler sum. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

open scoped ZeroObject

def atom (r : ℤ) := (HomologicalComplex.single Ambient (ComplexShape.up ℤ) r).obj (inc.obj line)

def item (r : ℤ) : FiniteH inc (atom r) := by
  intro j
  by_cases e : j = r
  · subst j
    exact ⟨line,(HomologicalComplex.homologyFunctorSingleIso Ambient
      (ComplexShape.up ℤ) r).symm.app (inc.obj line)⟩
  · exact ⟨0,(inc.map_isZero (isZero_zero Obj)).iso
      (HomologicalComplex.isZero_single_obj_homology _ r (inc.obj line) j e)⟩

theorem weight (r j : ℤ) : length.val (item r j).small = if j = r then 1 else 0 := by
  by_cases e : j = r
  · subst j
    simpa [item] using one
  · simp only [item,dif_neg e,if_neg e]
    exact length.zero _ (isZero_zero _)

def target : CochainComplex Ambient ℤ := 0
theorem none (j : ℤ) : IsZero ((H Ambient j).obj target) :=
  (H Ambient j).map_isZero (isZero_zero _)

def emptyH : FiniteH inc target :=
  fun j => ⟨0,(inc.map_isZero (isZero_zero Obj)).iso (none j)⟩

def vanish (r : ℤ) : atom r ⟶ target := 0

def back (r j : ℤ) : (H Ambient j).obj (mappingCone (vanish r)) ≅
    (H Ambient (j+1)).obj (atom r) := by
  refine obstruction (vanish r) j (none j) ≪≫ ?_
  rw [vanish,CategoryTheory.Functor.map_zero]
  exact kernelZeroIsoSource

def coneH (r : ℤ) : FiniteH inc (mappingCone (vanish r)) :=
  fun j => (item r (j+1)).along (back r j).symm

theorem cone_term (r j : ℤ) :
    length.val (coneH r j).small = if j+1 = r then 1 else 0 := weight _ _

theorem none_term (j : ℤ) : length.val (emptyH j).small = 0 :=
  length.zero _ (isZero_zero _)

def error (d : ℕ) (r : ℤ) :=
  euler length d (coneH r) - (euler length d emptyH - euler length d (item r))

theorem negative_term : length.val (coneH 0 (-1)).small = 1 := by
  norm_num [cone_term]

theorem endpoints : error 1 0 = 1 ∧ error 1 1 = 1 ∧ error 2 2 = -1 := by
  norm_num [error,euler,alt,Finset.sum_range_succ,cone_term,none_term,weight]

theorem not_monic : ¬Mono ((H Ambient 0).map (vanish 0)) := by
  intro m
  have z := cone_difference length 1 (vanish 0) (item 0) emptyH (coneH 0) m
    (HomologicalComplex.isZero_single_obj_homology _ 0 (inc.obj line) 1 (by decide))
  have e := endpoints.1
  rw [error,z,sub_self] at e
  exact zero_ne_one e

end RimEuler.Vector
