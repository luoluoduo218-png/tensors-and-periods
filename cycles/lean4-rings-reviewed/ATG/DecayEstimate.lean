import ATG.PacketSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! One integration by parts gives a matrix-entry bound uniform in
the frequency and in the representation. -/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Real
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] (D : Spectrum G Ω)

theorem Spectrum.unit_entry (z : Ω) (g : G) (i j : Fin (D.dim z)) :
    ‖D.rep z g i j‖ ≤ 1 := by
  let U := D.rep z g
  have e : U * Matrix.conjTranspose U = 1 := by
    unfold U
    rw [← D.adj,← map_mul,mul_inv_cancel,map_one]
  have row : ∑ k, ‖U i k‖^2 = 1 := by
    have m := congrArg (fun X => (X i i).re) e
    simp only [Matrix.mul_apply,Complex.re_sum,Matrix.conjTranspose_apply,
      Matrix.one_apply_eq,Complex.one_re] at m
    rw [← m]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  have q := (Finset.single_le_sum (f:=fun k => ‖U i k‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ j)).trans row.le
  change ‖U i j‖ ≤ 1
  nlinarith

def phase (u x : ℝ) := Complex.exp ((↑u * Complex.I) * ↑x)
def modulate (u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℂ := ↑(f x) * phase u x
def totalTail := ∫ x : ℝ, exp (-(1/4)*|x|)
theorem tail_nn : 0 ≤ totalTail := integral_nonneg fun _ => (exp_pos _).le

theorem modulate_bound (u : ℝ) {f : ℝ → ℝ} {r : ℝ} (hf : Continuous f)
    (h : ∀ x, |f x| ≤ r * exp (-(1/4)*|x|)) :
    Integrable (modulate u f) ∧ ‖∫ x, modulate u f x‖ ≤ r * totalTail := by
  have c : Continuous (phase u) := (continuous_const.mul Complex.continuous_ofReal).cexp
  have p : ∀ᵐ x : ℝ, ‖modulate u f x‖ ≤ r * exp (-(1/4)*|x|) := by
    filter_upwards with x
    simpa [modulate,phase,Complex.norm_exp,Complex.mul_re] using h x
  have t := (expTail (by norm_num : (0:ℝ) < 1/4)).const_mul r
  refine ⟨t.mono' ((Complex.continuous_ofReal.comp hf).mul c).aestronglyMeasurable p,?_⟩
  exact (norm_integral_le_of_norm_le t p).trans_eq (integral_const_mul _ _)

theorem parts (u : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : Integrable (modulate u f)) (k : Integrable (modulate u (deriv f))) :
    (∫ x, modulate u f x) * (↑u * Complex.I) = -∫ x, modulate u (deriv f) x := by
  let a := (↑u * Complex.I)
  have hd (x : ℝ) : HasDerivAt (phase u) (phase u x * a) x := by
    simpa [phase,a] using (((hasDerivAt_id' x).ofReal_comp.const_mul a).cexp)
  have e : (fun x => (f x:ℂ)) * (fun x => phase u x * a) =
      (fun x => modulate u f x * a) := by ext; simp [modulate,mul_assoc]
  have m := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x => (hf x).hasDerivAt.ofReal_comp) hd
    (by rw [e]; exact h.mul_const a) k h
  rw [← integral_mul_const]
  simp_rw [modulate,mul_assoc]
  exact m

variable [Fintype G] {a : Signed G} {k : ℕ} {r : ℝ}
omit [Group G] [Fintype G] in
theorem scalar_bound (hk : 1 ≤ k) (h : Jet k a r) (u : ℝ) (g : G) :
    ‖∫ x, modulate u (balance (a g).val) x‖ ≤ (2*totalTail*r)/(1+|u|) := by
  let f := balance (a g).val
  have c := balanced (smooth a g)
  obtain ⟨h₀,v₀⟩ := modulate_bound u c.continuous (r:=r) (by
    simpa only [iteratedDeriv_zero] using h.2 g 0 (Nat.zero_le _))
  have cd : Continuous (deriv f) := by
    rw [← iteratedDeriv_one]
    exact c.continuous_iteratedDeriv _ (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨h₁,v₁⟩ := modulate_bound u cd (r:=r) (by
    simpa only [iteratedDeriv_one] using h.2 g 1 hk)
  have eq := congrArg norm (parts u (c.differentiable (by simp)) h₀ h₁)
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,norm_neg] at eq
  rw [le_div_iff₀ (by positivity),mul_add,mul_one,eq]
  unfold f at v₁
  linarith

omit [Fintype G] in
theorem Spectrum.standard (z : Ω) (i j : Fin (D.dim z)) (a : Signed G) (g : G) (t : ℝ) :
    D.signal z i j a g t =
      modulate (D.freq z) (balance (a g).val) t * D.rep z g⁻¹ i j := by
  have e : D.point z * t = ↑(t/2:ℝ) + ((D.freq z:ℂ) * Complex.I) * t := by
    apply Complex.ext <;> simp [Spectrum.point,Complex.mul_re,Complex.mul_im]
    ring
  change (a g).val t • (Complex.exp (D.point z * t) * _) = _
  rw [Complex.real_smul,e,Complex.exp_add,modulate,balance,Complex.ofReal_mul,Complex.ofReal_exp,
    phase]
  ring

theorem Spectrum.fourier_bound (hk : 1 ≤ k) (h : Jet k a r) (z : Ω) (i j : Fin (D.dim z)) :
    ‖D.fourier a z i j‖ ≤ (2*totalTail*r)/(1+|D.freq z|) := by
  let b := (2*totalTail*r)/(1+|D.freq z|)
  have t (g : G) : ‖∫ x, D.signal z i j a g x‖ ≤ b := by
    simp_rw [D.standard,integral_mul_const,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (D.unit_entry _ _ _ _)).trans
      (scalar_bound hk h _ _)
  rw [D.matrix,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun g _ => t g))) (by positivity)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

end ATG.Cycle.Fine.Analytic
