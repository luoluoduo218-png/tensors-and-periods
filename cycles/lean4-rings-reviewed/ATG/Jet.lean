import ATG.Fourier

/-! Finite-order estimate on a representative, with η = 1/4 < 1/2. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace ATG.Cycle.Fine.Analytic
variable {G : Type} {a b : Signed G} {r s : ℝ} {k : ℕ}

def Jet (k : ℕ) (a : Signed G) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ g n, n ≤ k → ∀ t,
    |iteratedDeriv n (balance (a g).val) t| ≤ r * exp (-(1/4)*|t|)

theorem Jet.zero : Jet k (0 : Signed G) 0 := by
  refine ⟨le_rfl,?_⟩
  intro g n _ t
  have e : balance ((0 : Signed G) g).val = 0 := by ext; simp [balance]
  have d : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
    clear ‹n ≤ k›
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
  rw [e,d]
  simp

theorem Jet.add (ha : Jet k a r) (hb : Jet k b s) : Jet k (a+b) (r+s) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  intro g n hn t
  have e : balance ((a+b) g).val = balance (a g).val + balance (b g).val := by
    ext; simp [balance,mul_add]
  rw [e,iteratedDeriv_add
    ((balanced (smooth a g)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((balanced (smooth b g)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha.2 g n hn t) (hb.2 g n hn t))

theorem Jet.scale (ha : Jet k a r) (c : ℝ) : Jet k (c • a) (‖c‖ * r) := by
  refine ⟨mul_nonneg (norm_nonneg _) ha.1,?_⟩
  intro g n hn t
  have e : balance ((c • a) g).val = fun x => c * balance (a g).val x := by
    ext; simp [balance,mul_left_comm]
  rw [e,iteratedDeriv_const_mul
    ((balanced (smooth a g)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,abs_mul,
    mul_assoc,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ha.2 g n hn t) (abs_nonneg _)

theorem bounds [Fintype G] (a : Signed G) (k : ℕ) : ∃ r, Jet k a r := by
  have h (j : G × Fin (k+1)) : ∃ B : ℝ, ∀ t,
      |iteratedDeriv j.2.val (balance (a j.1).val) t| ≤ B * exp (-(1/4)*|t|) := by
    obtain ⟨_,d,hd,f⟩ := (show Rapid (a j.1).val from (a j.1).property)
    obtain ⟨B,p,u⟩ := f j.2
    exact ⟨B,fun t => (u t).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))) p)⟩
  choose B u using h
  obtain ⟨r,hr,e⟩ := widen B
  refine ⟨r,hr,?_⟩
  intro g n hn t
  exact (u (g,⟨n,by omega⟩) t).trans (mul_le_mul_of_nonneg_right (e _) (exp_pos _).le)

end ATG.Cycle.Fine.Analytic
