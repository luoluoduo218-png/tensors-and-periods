import Trace

set_option autoImplicit false
namespace RingPaper.Crossing
open RingPaper RingPaper.Renumber ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs SlotBridge
noncomputable section
variable {G Ω : Type} [Group G] {L : Level G}
def cross : Equiv.Perm (Edge 1) := Equiv.swap 1 2
theorem test1 (X : Divisor 1 L) :
  edges cross X 1 = flip (X.profile (pick 1 2 (by decide))) := by
  have h : (1:Edge 1) ≠ 2 := by decide
  have e : walk cross X 1 = Renumber.read X.profile 2 1 h.symm := by
    exact read_congr _ (by decide) (by decide) _ _
  rw [Renumber.edges,RingPaper.oriented,if_neg (by decide),e,read_swap _ h,Renumber.read,if_pos (by decide)]

theorem test2 (X : Divisor 1 L) :
  edges cross X 3 = X.profile (pick 0 3 (by decide)) := by
  have h : (0:Edge 1) ≠ 3 := by decide
  have e : walk cross X 3 = Renumber.read X.profile 3 0 h.symm := by
    exact read_congr _ (by decide) (by decide) _ _
  rw [Renumber.edges,RingPaper.oriented,if_pos (by decide),e,read_swap _ h,flip_flip,Renumber.read,if_pos (by decide)]

theorem test3 (X : Divisor 1 L) :
  edges cross X 2 = X.profile (pick 1 3 (by decide)) := by
  have h : (1:Edge 1) ≠ 3 := by decide
  have e : walk cross X 2 = Renumber.read X.profile 1 3 h := by
    exact read_congr _ (by decide) (by decide) _ _
  rw [Renumber.edges,RingPaper.oriented,if_neg (by decide),e,Renumber.read,if_pos (by decide)]

theorem test4 (X : Divisor 1 L) :
  edges cross X 0 = X.profile (pick 0 2 (by decide)) := by
  have h : (0:Edge 1) ≠ 2 := by decide
  have e : walk cross X 0 = Renumber.read X.profile 0 2 h := by
    exact read_congr _ (by decide) (by decide) _ _
  rw [Renumber.edges,RingPaper.oriented,if_neg (by decide),e,Renumber.read,if_pos (by decide)]

variable [Fintype G] (D : Spectrum G Ω)
theorem test5 (s : ℝ) (x : Edge 0 → Signed G) :
    -s * traceSum D (-x) = s * traceSum D x := by
  rw [subtractive_correction]; norm_num
theorem test6 (s : ℝ) (x : Edge 1 → Signed G) :
    -s * traceSum D (-x) = -s * traceSum D x := by
  rw [subtractive_correction]; norm_num
theorem test7 (s : ℝ) (x : Edge 2 → Signed G) :
    -s * traceSum D (-x) = s * traceSum D x := by
  rw [subtractive_correction]; norm_num
end
end RingPaper.Crossing
