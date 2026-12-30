import Axis.Margins
import Axis.Transport

/-! Exact agreement with the source graph on the reindexed full
diagram. The width proof does not drop null-seam masses. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω} (b : Outside n G)

theorem widths_eq (X : Div n L M) : adjusted X b = full X b := by
  funext i
  rw [adjusted,Fintype.sum_sum_type,← add_assoc,full,← Paper.adjusted_eq,Paper.adjusted]
  unfold fee
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [ordered,parts,Sum.elim_inr,fee,(Quantitative.masses_prod (b e)).1,
    (Quantitative.masses_prod (b e)).2,Paper.mu,Paper.nu]

theorem actual_graph (hb : Silent D b) (X : Div n L M) :
    gamma D (put b X) b = Paper.gamma D X := by
  rw [graph_restrict D _ b hb]
  simp only [put,Rebase.put,add_zero]
  rfl

theorem actual_price (hb : Silent D b) (X : Div n L M) :
    price D (put b X) b = Paper.price D X := by
  rw [price_restrict D _ b hb]
  simp only [put,Rebase.put,add_zero]
  rfl

theorem actual_matching (hb : Silent D b) (h : ∑ v, L.archWeight v = 1) (X : Div n L M)
    (A : Finset (Edge n)) :
    matching D (put b X) b A = Paper.matching D X A := by
  rw [matching,widths_eq,read b h,actual_price b hb,actual_graph b hb,
    Paper.matching,Paper.adjusted_eq]

theorem read_original (hb : Silent D b) (h : ∑ v, L.archWeight v = 1) (X : Div n L M)
    (A : Finset (Edge n)) :
    Paper.matching D (restore b X) A = matching D X b A := by
  rw [← actual_matching b hb h,back]


end AllPairs
end RimEuler
