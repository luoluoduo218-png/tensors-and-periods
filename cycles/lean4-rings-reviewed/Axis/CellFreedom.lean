import Axis.CellGraded
import Axis.CellValue
import Axis.CircleTrial

/-! The independence test survives all original time anchors. The test
diagrams have unit H⁰, but fail inertia on the width-two rectangle. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Test
open Graded

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω)
    (r : ℝ) (h : ∑ v, L.archWeight v = 1)

theorem table_value (X : Div n L M) (b : Outside n G) :
    atAll (base (exampleDiagram D r n L)) X b = atAll (family D r n L) X b := by
  rw [← at_table,exampleDiagram,read_value,value,poly_table,graph_table,evaluate,
    Diagnostic.predict,one_mul]

include h

theorem fails (n : ℕ) : ¬WideLaw (exampleDiagram D r n L) D := by
  intro bad
  let S := base (exampleDiagram D r n L)
  let Q := (restrict S 0).diagram
  let X := Graded.twice n L
  have w : WideRule S D := base_wide bad
  have u : ∀ j : ℤ, 0 < j → IsZero ((H Q.Big j).obj (Q.R (L.atBand 0 X))) := by
    refine w X 0 0 0 0 (fun _ => zero_allowance D) (fun _ => zero_allowance D)
      (fun _ => zero_allowance D) (fun i => ?_)
    unfold X
    rw [full,no_fee,add_zero,incident_zero,Graded.twice,realizes h]
    simp [charges]
  have a : atAll S X 0 = 1 := by
    have b : Q.len.val (Q.H (L.atBand 0 X) 0) = 1 := by
      have t : Q.H (L.atBand 0 X) 0 ≅ (H Gr 0).obj
          (model (value D r (embedTable X 0))) := Q.compare _ _
      exact (size.iso t).trans (zero_section _)
    exact (Q.of_wide (L.atBand 0 X) fun j hj _ => u j (by omega)).trans b
  have big : (1:ℝ) < 2^(n+3) := one_lt_pow₀ (by norm_num) (by omega)
  rw [show S = base (exampleDiagram D r n L) from rfl,table_value] at a
  exact big.ne ((twice_value D r h n).symm.trans a).symm

theorem arbitrary (X : Divisor n L) (u : circle X D)
    (z : ∀ i, D.fourier (rim X i) ≠ 0) (a : ℝ) :
    ∃ W : Diagram.{0,0} n L, UnitObject W ∧ ForestLaw W D ∧ EffectiveLaw W D ∧
      SlotLaw W D ∧ ¬ WideLaw W D ∧
      Quantitative.EulerData (core (base W) (other X) (fan X)).diagram D 1 ∧
      chi W X = a := by
  let c := a - poly X D univ
  let W := exampleDiagram D c n L
  have m : UnitObject W := measured_unit _
  have f : ForestLaw W D := Test.forest _ _ _ _
  have d : EffectiveLaw W D := deletion _ _ _ _
  refine ⟨W,m,f,d,slot_law _ _ _ _,fails D c h n,unit_fields h X u f d m,?_⟩
  have nf : ¬Graph.forest (graph X D) := by
    obtain ⟨v,t⟩ := (rim_iff _ _ _).mp ((circle_table X D).mp u)
    rw [← graph_keep,pinOnly,graph_table,graph_restrict _ _ _ t,Paper.gamma_eq D _ v,
      Graph.as_pairs,show support D (pinTable X).rim = univ from
        eq_univ_of_forall fun i => (live _ _ _).mpr (z i)]
    exact cycle_not_forest
  rw [show W = build (value D c) from rfl,read_value,value,if_neg nf]
  unfold c
  ring

end Test

end RimEuler.Cells
