import Conv.Scalar
import ATG.Fourier

/-! With the inverse representation in the packet, group convolution
multiplies matrices in the opposite order. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open ATG.Cycle.Fine ATG.Cycle.Fine.Analytic

namespace RingPaper
variable {G Ω : Type} [Group G] [Fintype G] (D : Spectrum G Ω)

theorem matrix_coeff (a : Signed G) (z : Ω) :
    D.fourier a z = (Fintype.card G:ℝ)⁻¹ •
      ∑ g, coeff (D.point z) (a g) • D.rep z g⁻¹ := by
  ext i j : 2
  rw [D.matrix,Matrix.smul_apply,Matrix.sum_apply]
  refine congrArg ((Fintype.card G:ℝ)⁻¹ • ·) (sum_congr rfl ?_)
  intro g _
  rw [Matrix.smul_apply,smul_eq_mul,coeff,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Spectrum.signal,wave,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,signal]
  ring

theorem finite_reverse {m : ℕ} (π : G →* ATG.Spectral.Mat m) (A B : G → ℂ) :
    (∑ g, (∑ j, A j * B (j⁻¹*g)) • π g⁻¹) =
      (∑ k, B k • π k⁻¹) * (∑ j, A j • π j⁻¹) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  let T (k : G) := (B k • π k⁻¹) * (A j • π j⁻¹)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft j⁻¹) T)
  refine sum_congr rfl fun g _ => ?_
  change _ = T (j⁻¹*g)
  simp only [T,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← map_mul,
    ← _root_.mul_inv_rev,mul_inv_cancel_left]
theorem fourier_conv (a b : Signed G) (z : Ω) :
    D.fourier (conv a b) z = D.fourier b z * D.fourier a z := by
  have h : (D.point z).re = 1/2 := rfl
  rw [matrix_coeff,matrix_coeff,matrix_coeff]
  simp_rw [coeff_conv h,smul_assoc,← Finset.smul_sum]
  rw [finite_reverse (D.rep z) (fun j => coeff (D.point z) (a j))
    (fun j => coeff (D.point z) (b j)), Matrix.smul_mul, Matrix.mul_smul]

end RingPaper
