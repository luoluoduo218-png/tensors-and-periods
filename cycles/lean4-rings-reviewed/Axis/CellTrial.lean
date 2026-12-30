import Axis.CellFreedom
import Axis.CellTables
import Axis.SquareTrial

/-! Regression examples with overlapping anchors of opposite signs,
a nonzero mass on a null exterior diagonal, and an actual live circle. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Test
open AllPairs.Diagnostic
local instance measurableTwo : MeasurableSpace Two := ⊤
local instance singletonTwo : MeasurableSingletonClass Two := ⟨fun _ => trivial⟩

def interval (a b : ℝ) (h : a < b) : Pole layer := atom (.time a b h 1)

def overlap : Pole layer :=
  interval 0 2 (by norm_num) - interval 1 4 (by norm_num)

theorem signs :
    (∀ v, overlap.val (.inl v) = 0) ∧
    overlap.val (.inr (0,1)) = 1 ∧ overlap.val (.inr (1,1)) = 0 ∧
    overlap.val (.inr (2,1)) = -1 ∧ overlap.val (.inr (4,1)) = 0 := by
  norm_num [overlap,interval,atom,indicator,Set.indicator,Set.mem_Ico]

theorem cost_overlap : mass overlap = -(1/2) := by
  rw [overlap,mass_sub,interval,interval,mass_time,mass_time]
  norm_num [Two]

def liveCircle (v : Edge n → ℝ) : Divisor n layer :=
  increase (embedTable (cycleInput v) 0) 0 overlap

theorem arbitrary_with_anchor (v : Edge n → ℝ) (a : ℝ) :
    ∃ W : Diagram.{0,0} n layer, UnitObject W ∧ ForestLaw W sample ∧
      EffectiveLaw W sample ∧ SlotLaw W sample ∧ ¬ WideLaw W sample ∧
      Quantitative.EulerData
        (core (base W) (other (liveCircle v)) (fan (liveCircle v))).diagram sample 1 ∧
      chi W (liveCircle v) = a := by
  have u : circle (liveCircle v) sample := by
    change circle (embedTable (cycleInput v) 0) sample
    unfold circle
    rw [parts_table]
    exact (rim_iff _ _ _).mpr ⟨clean_zero _ rfl,silent_zero _⟩
  exact arbitrary sample Diagnostic.normalized _ u (fun _ => live_input) a

theorem negative_scale {r s : ℝ} (lt : r < s) :
    -(1/2) * s < -(1/2) * r :=
  mul_lt_mul_of_neg_left lt (by norm_num)

theorem overlap_diagonal (W : Diagram 1 layer) (m : UnitObject W)
    (d : EffectiveLaw W sample) (i : Edge 1) :
    let X := embedTable square silentData
    chi W (increase X i overlap) - chi W X <
      -(1/2) * AllPairs.matching sample square 0 (univ.erase i) := by
  intro X
  have g : Erasable X i sample := by
    apply (Graph.subcriterion _ _ (simple _ _)).mp
    rw [show X = embedTable square silentData from rfl,graph_table,blank _ silent_nonzero.1]
    simp [Graph.subgraph,Graph.forest,Graph.simple]
  rw [signed_delta d X i overlap g,Cells.normalized _ m,one_mul,cost_overlap,
    show X = embedTable square silentData from rfl,poly_table]
  exact negative_scale (after_deleting_either i)

end Test

end RimEuler.Cells
