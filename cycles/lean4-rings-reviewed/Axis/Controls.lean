import Axis.Constant
import Axis.Three

/-! The complex axioms by themselves do not imply either printed
numerical input. These constant systems are not arithmetic frames. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

open AllPairs
open scoped ZeroObject
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {m : ℝ}
    {L : Level G} (h : ∑ v, L.archWeight v = 1) (D : Spectrum G Ω)

theorem wide (V : Obj) : WideRule (constant n L V) D := by
  intro _ _ _ _ _ _ _ _ _ _ j hj
  exact outside V j hj.ne'

theorem finite_slot (V : Obj) :
    SlotFinite (restrict (constant n L V) 0).diagram := by
  intro m p X
  have zero (j : ℤ) : IsZero ((H Ambient j).obj (mappingCone (𝟙 (point V)))) := by
    by_cases b : j = -1
    · subst j
      exact Lines.neg_zero _ (outside _ _ (by decide)) (by rw [CategoryTheory.Functor.map_id]; infer_instance)
    by_cases c : j = 0
    · subst j
      exact Lines.top_zero _ (outside _ _ (by decide)) (by rw [CategoryTheory.Functor.map_id]; infer_instance)
    exact cone_positive _ j (outside _ _ (by omega)) (outside _ _ c)
  refine ⟨fun j => ⟨(0 : Obj),(inc.map_isZero (isZero_zero Obj)).iso (zero j)⟩⟩

theorem norm_line (n : ℕ) : normalization (constant n L line) = 1 := by
  rw [← unit_value (S:=constant n L line) (fun j hj => outside line j hj.ne') 0,actual,one]

include h

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem fail_forest (n : ℕ) : ¬ForestRR (constant n L line) D := by
  intro a
  let X : Div n L 0 := realize L 0 0 0 0
  have z : gamma D X 0 = ∅ := by
    rw [graph_restrict D X 0 (silent_zero _),Paper.gamma_eq _ _ (clean_zero _ rfl)]
    have k : RimEuler.support D X.rim = ∅ := by ext i; simp [live,X,realize]
    rw [k,image_empty]
  have y := a X 0 (by rw [z]; exact ⟨by simp [Graph.simple],by simp⟩)
  have w : adjusted X 0 = 0 := by
    rw [widths_eq]; funext i; rw [full,no_fee,add_zero,realizes h]
  rw [actual,one,matching,z,Graph.no_edges (by simp [Graph.subgraph]),w,
    prod_eq_zero (mem_univ (0 : Edge n)) rfl,mul_zero] at y
  exact one_ne_zero y

theorem fail_deletion (n : ℕ) : ¬DeletionRR (constant n L line) D := by
  intro a
  let X := rectangle n L 0
  have z : gamma D X 0 = ∅ := by
    rw [graph_restrict D X 0 (silent_zero _),Paper.gamma_eq _ _ (clean_zero _ rfl)]
    have k : RimEuler.support D X.rim = ∅ := by ext i; simp [live,X,rectangle,realize]
    rw [k,image_empty]
  have y := a X 0 0 (L.unit 0) (by rintro (x|x) <;> simp [Level.unit])
    (by rw [z]; exact ⟨by simp [Graph.simple,Graph.subgraph],by simp [Graph.subgraph]⟩)
  have p : Paper.mass L 0 (L.unit 0) = 1 := L.normalized h 0
  have w : adjusted X 0 = fun _ => 1 := by
    rw [widths_eq]; funext i; rw [full,no_fee,add_zero,rectangle_width h]
  rw [actual,actual,sub_self,norm_line,p,matching,z,Graph.no_edges (by simp [Graph.subgraph]),w] at y
  simp at y

theorem fail_active (n : ℕ) : ¬ActiveForests (constant n L line) D :=
  fun a => fail_forest h D n (forest_from_active h (unit_higher h (wide D line)) a)

end RimEuler.Vector
