import Trace.Orientation
/-! The parity sign for a ring of subtractive conditions (end of §6).
The closing factor is conjugate linear, so -1 still contributes one minus. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix ATG.Spectral ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace RingPaper
variable {G Ω : Type} [Group G] {n m : ℕ}

theorem flip_zero : flip (0 : Signed G) = 0 := by
  funext g
  apply Subtype.ext
  funext t
  simp [flip_apply]

theorem flip_add (a b : Signed G) : flip (a+b) = flip a + flip b := by
  funext g
  apply Subtype.ext
  funext t
  simp [flip_apply,mul_add]

theorem flip_smul (r : ℝ) (a : Signed G) : flip (r • a) = r • flip a := by
  funext g
  apply Subtype.ext
  funext t
  simp [flip_apply,mul_left_comm]

theorem flip_neg (a : Signed G) : flip (-a) = -flip a := by
  funext g
  apply Subtype.ext
  funext t
  simp [flip_apply]

theorem oriented_neg (x : Edge n → Signed G) : oriented (-x) = -oriented x := by
  funext i
  by_cases h : i = close n <;> simp [oriented,h,flip_neg]

theorem trace_neg_product (v : List (Mat m)) :
    (v.map Neg.neg).prod.trace = (-1 : ℂ) ^ v.length * v.prod.trace := by
  rw [List.prod_map_neg]
  have eq (l : ℕ) : ((-1 : Mat m) ^ l * v.prod).trace =
      (-1 : ℂ) ^ l * v.prod.trace := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ',pow_succ' (-1 : ℂ),mul_assoc,neg_one_mul,trace_neg,ih,
        mul_assoc,neg_one_mul]
  exact eq _

variable [Fintype G] (D : Spectrum G Ω)

theorem term_neg (x : Edge n → Signed G) (z : Ω) :
    complexTerm D (-x) z = (-1 : ℂ) ^ (n+3) * complexTerm D x z := by
  have e : axisWord D (-x) z = (axisWord D x z).map Neg.neg := by
    simp only [axisWord,oriented_neg,List.map_reverse,List.map_map,List.map_ofFn,
      Function.comp_def,Pi.neg_apply,map_neg]
  rw [word_eq,e,trace_neg_product,word_eq]
  simp only [axisWord,List.length_map,List.length_reverse,List.length_ofFn]

theorem complex_neg (x : Edge n → Signed G) :
    complexTrace D (-x) = (-1 : ℂ) ^ (n+3) * complexTrace D x := by
  simp only [complexTrace,term_neg,tsum_mul_left]

theorem trace_neg_all (x : Edge n → Signed G) :
    traceSum D (-x) = (-1 : ℝ) ^ (n+3) * traceSum D x := by
  change (∑' z, (complexTerm D (-x) z).re) =
    (-1 : ℝ) ^ (n+3) * ∑' z, (complexTerm D x z).re
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [term_neg,show (-1:ℂ) ^ (n+3) = (((-1:ℝ) ^ (n+3) : ℝ):ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

theorem subtractive_correction (s : ℝ) (x : Edge n → Signed G) :
    -s * traceSum D (-x) = (-1 : ℝ) ^ (n+3+1) * s * traceSum D x := by
  rw [trace_neg_all,pow_succ]
  ring

end RingPaper
