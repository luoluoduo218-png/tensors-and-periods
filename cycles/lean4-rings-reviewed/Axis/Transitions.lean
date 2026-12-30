import Axis.Scores

/-! On a strict comparison, forget the two positive degrees and
act by the identity on the common degree-zero summand. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

def projection (r s : ℝ) : model r ⟶ model s where
  f j := if e : j = 0 then eqToHom (by subst j; rfl) else 0
  comm' := by intros; simp [model]

theorem project_twice (r s t : ℝ) :
    projection r s ≫ projection s t = projection r t := by
  ext j
  by_cases e : j = 0
  · subst j
    simp [projection]
  · simp [projection,e]

theorem inject (r s : ℝ) : Mono ((H Gr 0).map (projection r s)) := by
  haveI : Mono ((projection r s).f 0) := by simp [projection]; infer_instance
  haveI : Mono (HomologicalComplex.cyclesMap (projection r s) 0) :=
    mono_of_mono_fac (HomologicalComplex.cyclesMap_i _ _)
  let E := (model r).isoHomologyπ _ 0 rfl rfl
  let F := (model s).isoHomologyπ _ 0 rfl rfl
  have e : (H Gr 0).map (projection r s) =
      E.inv ≫ HomologicalComplex.cyclesMap (projection r s) 0 ≫ F.hom := by
    rw [Iso.eq_inv_comp]
    exact HomologicalComplex.homologyπ_naturality _ _
  rw [e]
  infer_instance

variable {A : Type} (t : A → ℝ) (x y z : A)

def move : model (t x) ⟶ model (t y) := by
  classical
  exact if e : x = y then eqToHom (by rw [e]) else projection _ _

theorem same : move t x x = 𝟙 _ := by simp [move]

theorem transit (no : x = z → x = y) :
    move t x y ≫ move t y z = move t x z := by
  by_cases e : x = y
  · subst y; rw [same,id_comp]
  by_cases f : y = z
  · subst z; rw [same,comp_id]
  simp [move,e,f,mt no e,project_twice]

theorem inj : Mono ((H Gr 0).map (move t x y)) := by
  by_cases e : x = y
  · subst y; rw [same,CategoryTheory.Functor.map_id]; infer_instance
  simp only [move,dif_neg e]
  exact inject _ _

end RimEuler.Graded
