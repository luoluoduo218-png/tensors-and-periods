import Phase.Expand

/-! Choice of phase from the bound of §7.1. The phase depends only on
the edge data. It is therefore fixed along every affine width pencil. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

def angle (E : Edge n → ℝ) (T : ℝ) :=
  if Real.sqrt (∏ i, E i) = 0 then 0 else
    Real.arccos ((-1:ℝ)^(n+3)*T/(2*Real.sqrt (∏ i, E i)))

variable (E : Edge n → ℝ) (T : ℝ)

theorem angle_mem : angle E T ∈ Set.Icc (0:ℝ) Real.pi := by
  unfold angle
  split
  · exact ⟨le_rfl,Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩

theorem sign_square (n : ℕ) : (-1:ℝ)^(n+3) * (-1)^(n+3) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem det_iff (hE : ∀ i, 0 ≤ E i) (w : Edge n → ℝ) (θ : ℝ) :
    (mat w E θ).det = ((m w E - T : ℝ) : ℂ) ↔
      T = 2*(-1:ℝ)^(n+3)*Real.sqrt (∏ i, E i)*Real.cos θ := by
  rw [det_expansion w E θ hE,Complex.ofReal_inj,pow_succ (-1:ℝ) (n+2)]
  constructor <;> intro h <;> linarith

theorem positive_iff (hE : ∀ i, 0 ≤ E i) (w : Edge n → ℝ) :
    (mat w E 0).det = ((m w E - T : ℝ) : ℂ) ↔
      T = 2*(-1:ℝ)^(n+3)*Real.sqrt (∏ i, E i) := by
  rw [det_iff E T hE,Real.cos_zero,mul_one]

theorem necessary (hE : ∀ i, 0 ≤ E i) {w : Edge n → ℝ} {θ : ℝ}
    (h : (mat w E θ).det = ((m w E - T : ℝ) : ℂ)) :
    |T| ≤ 2*Real.sqrt (∏ i, E i) := by
  rw [(det_iff E T hE w θ).mp h,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

variable (hE : ∀ i, 0 ≤ E i) (hT : |T| ≤ 2*Real.sqrt (∏ i, E i))
include hT

theorem vanish (z : Real.sqrt (∏ i, E i) = 0) : T = 0 := by
  rw [z,mul_zero] at hT
  exact abs_nonpos_iff.mp hT

theorem angle_cos (r : 0 < Real.sqrt (∏ i, E i)) :
    Real.cos (angle E T) = (-1:ℝ)^(n+3)*T/(2*Real.sqrt (∏ i, E i)) := by
  have c : |(-1:ℝ)^(n+3)*T/(2*Real.sqrt (∏ i, E i))| ≤ 1 := by
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt (∏ i, E i)),
      div_le_iff₀ (by positivity),one_mul]
    exact hT
  rw [angle,if_neg r.ne']
  exact Real.cos_arccos (abs_le.mp c).1 (abs_le.mp c).2

theorem zero_edge {i : Edge n} (he : E i = 0) :
    T = 0 ∧ angle E T = 0 := by
  have z : Real.sqrt (∏ j, E j) = 0 := by
    rw [prod_eq_zero (mem_univ i) he,Real.sqrt_zero]
  exact ⟨vanish E T hT z,if_pos z⟩

include hE

theorem det_angle (w : Edge n → ℝ) :
    (mat w E (angle E T)).det = ((m w E - T : ℝ) : ℂ) := by
  rw [det_iff E T hE]
  rcases (Real.sqrt_nonneg (∏ i, E i)).eq_or_lt with z|r
  · rw [vanish E T hT z.symm,← z,mul_zero,zero_mul]
  rw [angle_cos E T hT r,← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination -2 * Real.sqrt (∏ i, E i) * T * sign_square n

theorem choose_phase :
    ∃ θ ∈ Set.Icc (0:ℝ) Real.pi, ∀ w : Edge n → ℝ,
      (mat w E θ).det = ((m w E - T : ℝ) : ℂ) :=
  ⟨angle E T,angle_mem E T,det_angle E T hE hT⟩

theorem original_iff (w : Edge n → ℝ) :
    (mat w E 0).det = ((m w E - T : ℝ) : ℂ) ↔
      Real.sqrt (∏ i, E i) = 0 ∨ T = 2*(-1:ℝ)^(n+3)*Real.sqrt (∏ i, E i) := by
  rw [positive_iff E T hE]
  refine ⟨Or.inr,fun h => ?_⟩
  rcases h with z|t
  · rw [vanish E T hT z,z,mul_zero]
  · exact t

end RingPaper.Phase
