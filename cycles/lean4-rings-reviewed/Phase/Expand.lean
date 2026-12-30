import Phase.Matrix

/-! Evaluation of the determinant at the three classes of permutations.
The energy in a transposition appears with its permutation sign. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

variable (w E : Edge n → ℝ) (θ : ℝ)

theorem sign_factors {S : Finset (Edge n)} (h : S ∈ matchings (prev n)) :
    ((Equiv.Perm.sign (exchange S) : ℤ) : ℂ) =
      ∏ i, if i ∈ S then (-1:ℂ) else 1 := by
  rw [exchange_sign h,← prod_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,prod_const]
  simp

theorem exchange_value (hE : ∀ i, 0 ≤ E i) {S : Finset (Edge n)}
    (h : S ∈ matchings (prev n)) :
    summand w E θ (exchange S) =
      (term (prev n) w 0 0 (fun i _ => E i) S (fun _ => false) : ℂ) := by
  let u : Edge n → ℂ := fun i => if i ∈ S then weight E θ i else 1
  let t : Edge n → ℂ := fun i => if i ∈ S then 1 else if prev n i ∈ S then 1 else w i
  have e (i : Edge n) : mat w E θ (exchange S i) i = u i * star (u (prev n i)) * t i := by
    rw [exchange_apply h]
    by_cases a : i ∈ S
    · simp only [a,match_prev h a,u,t,if_true,if_false,forward,star_one,mul_one]
    by_cases b : prev n i ∈ S
    · have f := backwards w E θ (prev n i)
      rw [after_before] at f
      simp only [a,b,u,t,if_true,if_false,f,one_mul,mul_one]
    simp only [a,b,u,t,if_false,diagonal,star_one,one_mul]
  rw [summand,sign_factors h,term,Complex.ofReal_prod]
  simp_rw [e]
  have g : (∏ i, star (u (prev n i))) = ∏ i, star (u i) :=
    Equiv.prod_comp (prev n) (fun i => star (u i))
  rw [prod_mul_distrib,prod_mul_distrib,g,← prod_mul_distrib,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases a : i ∈ S
  · simp only [u,t,a,if_true,square_weight E θ hE,mul_one,neg_one_mul,Complex.ofReal_neg]
  by_cases b : prev n i ∈ S <;>
    simp only [u,t,a,b,if_false,if_true,star_one,one_mul,Complex.ofReal_one,
      Bool.false_eq_true,add_zero]

theorem prod_root (hE : ∀ i, 0 ≤ E i) :
    ∏ i, Real.sqrt (E i) = Real.sqrt (∏ i, E i) := by
  have h : (∏ i, Real.sqrt (E i)) ^ 2 = ∏ i, E i := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => Real.sq_sqrt (hE i)
  rw [← h, Real.sqrt_sq (prod_nonneg fun _ _ => Real.sqrt_nonneg _)]

theorem prod_weight (hE : ∀ i, 0 ≤ E i) :
    ∏ i, weight E θ i = Complex.exp (θ * Complex.I) * Real.sqrt (∏ i, E i) := by
  simp only [weight,twist,prod_mul_distrib,prod_ite_eq',mem_univ,if_true,
    ← Complex.ofReal_prod,prod_root E hE]

theorem forward_sign (n : ℕ) :
    ((Equiv.Perm.sign (after n) : ℤ) : ℂ) = (-1:ℂ)^(n+2) := by
  rw [sign_finRotate]
  simp

theorem reverse_sign (n : ℕ) :
    ((Equiv.Perm.sign (prev n) : ℤ) : ℂ) = (-1:ℂ)^(n+2) := by
  change ((Equiv.Perm.sign (after n)⁻¹ : ℤ) : ℂ) = _
  rw [Equiv.Perm.sign_inv,forward_sign]

theorem forward_value (hE : ∀ i, 0 ≤ E i) :
    summand w E θ (after n) =
      (-1:ℂ)^(n+2) * (Complex.exp (θ * Complex.I) * Real.sqrt (∏ i, E i)) := by
  simp only [summand,forward_sign,forward,prod_weight E θ hE]

theorem reverse_value (hE : ∀ i, 0 ≤ E i) :
    summand w E θ (prev n) =
      (-1:ℂ)^(n+2) * star (Complex.exp (θ * Complex.I) * Real.sqrt (∏ i, E i)) := by
  have b (i : Edge n) : mat w E θ (prev n i) i = star (weight E θ (prev n i)) := by
    simpa only [after_before] using backwards w E θ (prev n i)
  have q : (∏ i, star (weight E θ (prev n i))) = ∏ i, star (weight E θ i) :=
    Equiv.prod_comp (prev n) (fun i => star (weight E θ i))
  rw [summand,reverse_sign]
  simp_rw [b]
  rw [q,← star_prod,prod_weight E θ hE]

theorem two_rotations (hE : ∀ i, 0 ≤ E i) :
    summand w E θ (after n) + summand w E θ (prev n) =
      ((2*(-1:ℝ)^(n+2)*Real.sqrt (∏ i, E i)*Real.cos θ : ℝ) : ℂ) := by
  rw [forward_value w E θ hE,reverse_value w E θ hE,Complex.exp_mul_I]
  simp only [Complex.star_def,map_mul,map_add,← Complex.ofReal_sin,← Complex.ofReal_cos,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem det_expansion (hE : ∀ i, 0 ≤ E i) :
    (mat w E θ).det =
      ((m w E + 2*(-1:ℝ)^(n+2)*Real.sqrt (∏ i, E i)*Real.cos θ : ℝ) : ℂ) := by
  rw [Matrix.det_apply']
  change ∑ σ, summand w E θ σ = _
  rw [decompose _ (off_band w E θ),add_assoc,two_rotations w E θ hE,
    Complex.ofReal_add,m,model,Complex.ofReal_sum]
  exact congrArg (· + _) (sum_congr rfl fun _ h => exchange_value w E θ hE h)

end RingPaper.Phase
