import Axis.Coordinates

/-! A formal non-uniqueness test for Vol. I L9477–9486. These are
numerical functions, with no claim of realization by a cohomology
functor. The forest and deletion identities alone do not fix a cycle. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


namespace Diagnostic
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : Spectrum G Ω) (s r : ℝ) (X : Div n L M) (b : Outside n G)

def predict := by
  classical
  exact s * matching D X b univ + if Graph.forest (gamma D X b) then 0 else r

omit [MeasurableSingletonClass G] in
theorem agrees (f : Graph.forest (gamma D X b)) :
    predict D s r X b = s * matching D X b univ := by
  simp [predict,f]

theorem delta (i : Edge n) (P : L.At M → ℝ) :
    predict D s r (Paper.plus X i P) b - predict D s r X b =
      s * Paper.mass L M P * matching D X b (univ.erase i) := by
  have same : gamma D (Paper.plus X i P) b = gamma D X b := rfl
  unfold predict
  rw [same,add_sub_add_right_eq_sub,← mul_sub,match_delta,mul_assoc]

omit [MeasurableSingletonClass G] in
theorem by_width {N : ℝ} (Y : Div n L N) (u : X.rim = Y.rim) (t : X.chord = Y.chord)
    (e : adjusted X b = adjusted Y b) : predict D s r X b = predict D s r Y b := by
  have eq : parts X b = parts Y b := by
    funext k
    rcases k with (i|j)|k
    · exact congrFun u i
    · exact congrFun t j
    · rfl
  have q : price D X b = price D Y b := by
    funext p
    unfold price
    exact sum_congr rfl (fun i _ => by rw [congrFun eq i])
  have a : gamma D X b = gamma D Y b := by
    classical
    unfold gamma
    congr 1
    exact filter_congr (fun i _ => by rw [congrFun eq i])
  by_cases g : Graph.forest (gamma D X b)
  · have j : Graph.forest (gamma D Y b) := a ▸ g
    simp only [predict,if_pos g,if_pos j,matching,e,a,q]
  · have j : ¬Graph.forest (gamma D Y b) := a ▸ g
    simp only [predict,if_neg g,if_neg j,matching,e,a,q]

theorem free_constant (u : RimOnly D X b) (z : ∀ i, D.fourier (X.rim i) ≠ 0) :
    predict D s r X b - predict D s 0 X b = r := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  have f : ¬Graph.forest (gamma D X b) := by
    rw [graph_restrict _ _ _ t,Paper.gamma_eq D _ c,Graph.as_pairs]
    have a : support D X.rim = univ := eq_univ_of_forall fun i => (live D X.rim i).mpr (z i)
    rw [a]
    exact cycle_not_forest
  simp [predict,f]

end Diagnostic

end AllPairs
end RimEuler
