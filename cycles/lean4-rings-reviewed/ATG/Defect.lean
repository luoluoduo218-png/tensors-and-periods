import ATG.Frame

/-! A check of the signed identity in §4.3 of the cycle paper.
The two nonnegative terms are actual cokernel and kernel lengths. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G] [NormedAddCommGroup V]
    {n : ℕ} {A : Seam S G} {P : S →+ V} {H : Arithmetic (Edge n) P}
    {c : S} {M : ℝ} {T : Atlas A c M} {x d : Edge n → S} {b : Edge n → ℝ} {h : ℕ → S}

namespace Diagram
variable (F : Diagram A H T x d b h)

def sumCuts (j : Bool) := pathSpan F.edge (n+1) ⊔ F.last j

theorem pin_le (ch : Chain A (atEdge d) h (n+1)) (pay : T.admissible (h (n+1))) :
    F.sumCuts true ≤ F.sumCuts false := by
  have le (j) (hj : j ≤ n+1) : F.edge j ≤ pathSpan F.edge (n+1) :=
    le_sup (mem_range.mpr (Nat.lt_succ_of_le hj))
  have inc (i) (hi : i ≤ n+1) : F.aux i ≤ pathSpan F.edge (n+1) := by
    induction i with
    | zero => exact F.first.le.trans (le _ hi)
    | succ i ih =>
      exact (F.laws.rule4 i hi (absoluteLabels A (ch.step i hi))).trans
        (sup_le (ih (Nat.le_of_succ_le hi)) (le _ hi))
  exact sup_le le_sup_left ((F.laws.rule3 (T.pays pay)).trans (sup_le_sup_right (inc _ le_rfl) _))

variable [NormedSpace ℝ V]
theorem defect (D : Spectral.Family V Ω) (s : ℝ)
    (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (base : Edge n → ℝ) (ch : Chain A (atEdge d) h (n+1)) (pay : T.admissible (h (n+1))) :
    s * (pathMass A.μ d * T.price (h (n+1))) - box (actual A H base) x d =
      F.len.val (cokernel (Subobject.ofLE _ _ (F.pin_le ch pay))) +
        F.len.val (Limits.kernel (F.branch false).f) := by
  rw [shift A H D s normal base b,F.len.quotient]
  have left := F.laws.markEuler
  rw [F.sections.exactH0 true,F.sections.injectiveMark,pinValue A H D s normal] at left
  have right := F.laws.closeEuler
  rw [F.sections.exactH0 false] at right
  change _ - mixed (fun u => actual A H b (vertex x d u)) = _
  rw [← left,← right,← F.loss]
  change _ = (F.sections.len (pathSpan F.sections.edge (n+1) ⊔ F.sections.finalCut false) -
    F.sections.len (pathSpan F.sections.edge (n+1) ⊔ F.sections.finalCut true)) + _
  ring

end Diagram
end ATG.Cycle.Fine
