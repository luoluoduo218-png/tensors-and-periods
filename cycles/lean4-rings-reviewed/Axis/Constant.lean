import Axis.Dimension
import Axis.Complete

/-! A concrete constant system. No Riemann--Roch inputs enter. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

open AllPairs
open scoped ZeroObject
abbrev Ambient := ModuleCat.{0} ℚ

def point (V : Obj) := (Lines.single Ambient).obj (inc.obj V)

def degreeZero (V : Obj) : inc.obj V ≅ (H Ambient 0).obj (point V) :=
  (HomologicalComplex.homologyFunctorSingleIso Ambient (ComplexShape.up ℤ) 0).symm.app (inc.obj V)

theorem outside (V : Obj) (j : ℤ) (d : j ≠ 0) : IsZero ((H Ambient j).obj (point V)) :=
  HomologicalComplex.isZero_single_obj_homology _ 0 (inc.obj V) j d

def finiteH (V : Obj) : FiniteH inc (point V) := by
  intro j
  by_cases e : j = 0
  · subst j
    exact ⟨V,degreeZero V⟩
  · exact ⟨0,(inc.map_isZero (isZero_zero Obj)).iso (outside V j e)⟩

def constant {G : Type} [Group G] [Fintype G] (n : ℕ) (L : Level G) (V : Obj) :
    System n L where
  C := Obj
  len := length
  Big := Ambient
  embed := inc
  R _ _ := point V
  finite _ _ j := ⟨_,⟨(finiteH V j).iso⟩⟩
  up _ _ := 𝟙 (point V)
  ident _ _ := rfl
  comp _ _ _ _ := Category.id_comp _
  amplitude _ _ j u := outside V j (by omega)
  single _ {_ _} _ _ := Lines.neg_zero (𝟙 (point V)) (outside V (-1) (by decide))
    (by rw [CategoryTheory.Functor.map_id]; infer_instance)

theorem finite_length (V : Obj) : length.val (finiteH V 0).small = length.val V :=
  length.iso (inc.preimageIso ((finiteH V 0).iso ≪≫ (degreeZero V).symm))

theorem chi (V : Obj) (n : ℕ) : euler length (n+4) (finiteH V) = length.val V := by
  unfold euler alt
  rw [sum_eq_single 0]
  · simp [finite_length]
  · intro j _ d
    have z := outside V j (by omega)
    have r := z.of_iso (finiteH V j).iso
    have q : IsZero (finiteH V j).small := by
      rw [IsZero.iff_id_eq_zero]
      apply inc.map_injective
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).mp r
    simp only [length.zero _ q,mul_zero]
  · simp

theorem actual {G : Type} [Group G] [Fintype G] {n : ℕ} {L : Level G} {m : ℝ}
    (V : Obj) (X : Div n L m) (b : Outside n G) :
    atAll (constant n L V) X b = length.val V := by
  let Q := restrict (constant n L V) b
  exact (unique (F:=inc) length (n+4) (reps Q.diagram (L.atBand m X)) (finiteH V)).trans (chi V n)

end RimEuler.Vector
