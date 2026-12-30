import Phase.Choose
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! The same Hermitian matrix works at every point of the width pencil.
The determinant factorization below holds with a complex parameter. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

open scoped Matrix
variable (v : Edge n → ℝ) (A : Matrix (Edge n) (Edge n) ℂ)

def H := Matrix.diagonal (fun i => (v i : ℂ))

def root := Matrix.diagonal (fun i => (Real.sqrt (v i) : ℂ))

def invRoot := Matrix.diagonal (fun i => (Real.sqrt (v i) : ℂ)⁻¹)

def normalized := invRoot v * A * invRoot v

theorem root_sq (hv : ∀ i, 0 < v i) : root v * root v = H v := by
  rw [root,Matrix.diagonal_mul_diagonal,H]
  apply congrArg Matrix.diagonal
  funext i
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hv i).le]

theorem root_inv (hv : ∀ i, 0 < v i) : root v * invRoot v = 1 := by
  have nz (i : Edge n) : (Real.sqrt (v i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hv i)).ne'
  simp only [root,invRoot,Matrix.diagonal_mul_diagonal,mul_inv_cancel₀ (nz _),Matrix.diagonal_one]

theorem inv_root (hv : ∀ i, 0 < v i) : invRoot v * root v = 1 :=
  by
    have nz (i : Edge n) : (Real.sqrt (v i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hv i)).ne'
    simp only [root,invRoot,Matrix.diagonal_mul_diagonal,inv_mul_cancel₀ (nz _),Matrix.diagonal_one]

theorem inv_hermitian : (invRoot v).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  by_cases e : i = j
  · subst j; simp [invRoot]
  · rw [invRoot,Matrix.diagonal_apply_ne _ (Ne.symm e),Matrix.diagonal_apply_ne _ e,star_zero]

theorem normalized_hermitian (ha : A.IsHermitian) : (normalized v A).IsHermitian := by
  unfold Matrix.IsHermitian normalized
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha.eq,(inv_hermitian v).eq,mul_assoc]

theorem recover (hv : ∀ i, 0 < v i) (z : ℂ) :
    A + z • H v = root v * (normalized v A + z • 1) * root v := by
  rw [normalized,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,root_sq v hv]
  rw [← mul_assoc,← mul_assoc,root_inv v hv,one_mul,mul_assoc,inv_root v hv,mul_one]

theorem pencil_det (hv : ∀ i, 0 < v i) (z : ℂ) :
    (A + z • H v).det = (H v).det * (normalized v A + z • 1).det := by
  rw [recover v A hv z,Matrix.det_mul_right_comm,root_sq v hv,Matrix.det_mul]

theorem translate (w E : Edge n → ℝ) (θ t : ℝ) :
    mat (fun i => w i + t * v i) E θ = mat w E θ + (t:ℂ) • H v := by
  ext i j : 2
  rw [Matrix.add_apply,Matrix.smul_apply,H]
  by_cases e : i = j
  · subst j
    rw [diagonal,diagonal,Matrix.diagonal_apply_eq,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  · rw [Matrix.diagonal_apply_ne _ e,smul_zero,add_zero]
    unfold mat; rw [if_neg e,if_neg e]

theorem det_shift (h : A.IsHermitian) (z : ℂ) :
    (A + z • 1).det = ∏ i, ((h.eigenvalues i : ℂ) + z) := by
  let U := (h.eigenvectorUnitary : Matrix (Edge n) (Edge n) ℂ)
  let q := fun i => (h.eigenvalues i : ℂ)
  have inv : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  have a : A = U * Matrix.diagonal q * star U := h.spectral_theorem
  have identity : A + z • 1 = U * (Matrix.diagonal q + z • 1) * star U := by
    rw [mul_add,add_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,inv,← a]
  have diag : Matrix.diagonal q + z • 1 = Matrix.diagonal (fun i => q i + z) := by
    have one : z • (1 : Matrix (Edge n) (Edge n) ℂ) =
        Matrix.diagonal (fun _ => z) := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
      simp [Pi.smul_def]
    rw [one,Matrix.diagonal_add]
  rw [identity,Matrix.det_mul_right_comm,inv,one_mul,diag,Matrix.det_diagonal]

theorem det_factor (h : A.IsHermitian) (hv : ∀ i, 0 < v i) (z : ℂ) :
    (A + z • H v).det = ((∏ i, v i) : ℝ) *
      ∏ i, (((normalized_hermitian v A h).eigenvalues i : ℂ) + z) := by
  rw [pencil_det v A hv,det_shift _ (normalized_hermitian v A h),H,Matrix.det_diagonal,
    Complex.ofReal_prod]

end RingPaper.Phase
