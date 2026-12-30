import Axis.Graph
import Axis.Measure
import Axis.Active

/-! The source hypotheses will quantify over the complete packet
support of the available pairs, not over missing rim-edge indices. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : Spectrum G Ω) (X : Div n L M)

def gamma : Graph.Edges (Edge n) := by
  classical
  exact (univ.filter fun s => transform D (side X s) ≠ 0).image pair

def price (e : Finset (Edge n)) :=
  ∑ s, if pair s = e then cost D (side X s) else 0

def matching (A : Finset (Edge n)) :=
  Graph.sum (adjusted X) (price D X) A (gamma D X)

omit [MeasurableSingletonClass G] in
theorem graph_simple : Graph.simple (gamma D X) := by
  intro e he
  obtain ⟨s,_,rfl⟩ := mem_image.mp he
  exact pair_size s

theorem live_pair (s : Side n) : pair s ∈ gamma D X ↔ D.fourier (side X s) ≠ 0 := by
  classical
  simp [gamma,mem_image,pair_injective.eq_iff,transform_eq]

theorem pair_price (s : Side n) : price D X (pair s) = quadratic D (side X s) := by
  simp [price,pair_injective.eq_iff,cost_eq]

theorem gamma_eq (hc : Clean D X) : gamma D X = (support D X.rim).image ends := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    have ne : transform D (side X s) ≠ 0 := (mem_filter.mp hs).2
    rw [transform_eq] at ne
    rcases s with i|j
    · exact mem_image.mpr ⟨i,(live _ _ _).mpr ne,(rim_pair i).symm⟩
    · exact (ne (hc j)).elim
  · intro h
    obtain ⟨i,hs,rfl⟩ := mem_image.mp h
    rw [← rim_pair,live_pair]
    exact (live _ _ _).mp hs

theorem forest_iff (hc : Clean D X) (A : Finset (Edge n)) :
    Graph.forest (Graph.subgraph (gamma D X) A) ↔
      RimEuler.Forest (induced A (support D X.rim)) := by
  rw [gamma_eq D X hc,Graph.subgraph_labels,Graph.as_pairs]

theorem match_eq (hc : Clean D X) (A : Finset (Edge n)) :
    matching D X A = value D X A := by
  have e : (fun i => price D X (ends i)) = energy D X.rim := by
    funext i
    rw [← rim_pair,pair_price]
    rfl
  rw [matching,gamma_eq D X hc,Graph.pair_sum,e,adjusted_eq]
  rfl

end Paper

end RimEuler
