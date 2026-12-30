import Phase.Classify
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Matrix entries for §7.2. Columns are sources of the forward permutations.
Thus at the closing edge the phase is in (0,N-1), not (N-1,0). -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

def m (w E : Edge n → ℝ) :=
  model (prev n) w 0 0 (fun i _ => E i) (fun _ => false)

def twist (θ : ℝ) (i : Edge n) : ℂ :=
  if i = close n then Complex.exp (θ * Complex.I) else 1

def weight (E : Edge n → ℝ) (θ : ℝ) (i : Edge n) : ℂ :=
  twist θ i * Real.sqrt (E i)

def mat (w E : Edge n → ℝ) (θ : ℝ) : Matrix (Edge n) (Edge n) ℂ :=
  fun i j => if i = j then w i
    else if i = after n j then weight E θ j
    else if j = after n i then star (weight E θ i)
    else 0

variable (w E : Edge n → ℝ) (θ : ℝ)

theorem diagonal (i : Edge n) : mat w E θ i i = w i := if_pos rfl

theorem forward (i : Edge n) :
    mat w E θ (after n i) i = weight E θ i := by
  rw [mat,if_neg (next_ne i),if_pos rfl]

theorem backwards (i : Edge n) :
    mat w E θ i (after n i) = star (weight E θ i) := by
  rw [mat,if_neg (next_ne i).symm,if_neg (two_ne i).symm,if_pos rfl]

theorem closing :
    mat w E θ 0 (close n) = Complex.exp (θ * Complex.I) * Real.sqrt (E (close n)) := by
  have last : after n (close n) = 0 := Fin.ext (by simp only [next_value,if_true,Fin.val_zero])
  rw [← last,forward,weight,twist,if_pos rfl]

theorem path {i : Edge n} (h : i ≠ close n) :
    mat w E θ (after n i) i = Real.sqrt (E i) ∧
    mat w E θ i (after n i) = Real.sqrt (E i) := by
  rw [forward,backwards,weight,twist,if_neg h,one_mul]
  simp

theorem off_path {i j : Edge n} (d : i ≠ j) (a : i ≠ after n j) (b : j ≠ after n i) :
    mat w E θ i j = 0 := by rw [mat,if_neg d,if_neg a,if_neg b]

theorem hermitian : (mat w E θ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases d : i = j
  · subst j; rw [diagonal]; simp
  by_cases a : i = after n j
  · subst i; rw [backwards,forward,star_star]
  by_cases b : j = after n i
  · subst j; rw [forward,backwards]
  rw [off_path w E θ d a b,off_path w E θ (Ne.symm d) b a,star_zero]

theorem norm_twist (i : Edge n) : twist θ i * star (twist θ i) = 1 := by
  unfold twist
  split
  · rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
    simp
  · simp

theorem square_weight (hE : ∀ i, 0 ≤ E i) (i : Edge n) :
    weight E θ i * star (weight E θ i) = E i := by
  rw [weight,star_mul',mul_mul_mul_comm,norm_twist,one_mul]
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hE i)]

def summand (σ : Equiv.Perm (Edge n)) :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, mat w E θ (σ i) i

theorem off_band (σ : Equiv.Perm (Edge n)) (bad : ¬Local σ) :
    summand w E θ σ = 0 := by
  unfold Local at bad
  push_neg at bad
  obtain ⟨i,d,a,b⟩ := bad
  rw [summand,prod_eq_zero (f:=fun j => mat w E θ (σ j) j) (mem_univ i) (off_path w E θ d a
    (fun eq => b ((after n).symm_apply_eq.mpr eq).symm)),mul_zero]

end RingPaper.Phase
