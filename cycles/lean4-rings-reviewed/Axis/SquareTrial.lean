import Axis.Sample
import Axis.Centered

/-! A square where forgetting the missing pair, or dropping its
masses on deletion, changes the actual matching polynomial. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


namespace Diagnostic
open Quantitative Quantitative.Example
open Real MeasureTheory

local instance : MeasurableSpace Two := ⊤
local instance : MeasurableSingletonClass Two := ⟨fun _ => trivial⟩

def diagonal : Extra 1 := ⟨(1,3),by decide⟩
def silentData : Outside 1 Two := fun _ => copy quiet
def square := rectangle 1 layer 0

theorem only_diag : (univ : Finset (Extra 1)) = {diagonal} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_univ diagonal))
    (by rw [card_univ,count_extra,card_singleton])).symm

theorem silent_nonzero : Silent sample silentData ∧ silentData ≠ 0 := by
  refine ⟨fun _ => quiet_packet,fun e => ?_⟩
  have z : copy quiet = 0 := congrFun e diagonal
  have a := both_endpoints.1
  rw [z,map_zero] at a
  exact lt_irrefl _ a

theorem diag_fees (i : Edge 1) :
    fee silentData i = (if (1 : Edge 1) = i then (seam Two).μ (copy quiet) else 0) +
      (if (3 : Edge 1) = i then (seam Two).ν (copy quiet) else 0) := by
  rw [fee,only_diag,sum_singleton]
  rfl

theorem blank (b : Outside 1 Two) (s : Silent sample b) :
    gamma sample square b = ∅ := by
  rw [graph_restrict _ _ _ s,Paper.gamma_eq sample square (clean_zero sample rfl)]
  have z : RimEuler.support sample square.rim = ∅ := by
    ext i
    simp [live,square,rectangle,realize]
  rw [z,image_empty]

theorem strict_change (A : Finset (Edge 1)) (t : 1 ∈ A ∨ 3 ∈ A) :
    matching sample square 0 A < matching sample square silentData A := by
  rw [matching,matching,blank _ (silent_zero _),blank _ silent_nonzero.1,
    Graph.no_edges (by simp [Graph.subgraph]),Graph.no_edges (by simp [Graph.subgraph]),
    widths_eq,widths_eq]
  have a := both_endpoints
  have zero (i : Edge 1) : full square 0 i = 1 := by
    rw [full,square,rectangle_width normalized,no_fee,add_zero]
  have cost (i : Edge 1) : full square silentData i = 1 + fee silentData i := by
    rw [full,square,rectangle_width normalized]
  refine prod_lt_prod (fun i _ => by rw [zero]; norm_num) (fun i _ => ?_) ?_
  · rw [zero,cost,diag_fees]
    split_ifs <;> linarith [a.1,a.2]
  · rcases t with r|r
    · exact ⟨1,r,by rw [zero,cost,diag_fees,if_pos rfl,if_neg (by decide)]; linarith [a.1]⟩
    · exact ⟨3,r,by rw [zero,cost,diag_fees,if_neg (by decide),if_pos rfl]; linarith [a.2]⟩

theorem after_deleting_either (i : Edge 1) :
    matching sample square 0 (univ.erase i) <
      matching sample square silentData (univ.erase i) := by
  apply strict_change
  by_cases h : i = 1
  · right; subst i; decide
  · exact Or.inl (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)

end Diagnostic

end AllPairs
end RimEuler
