import Conv.Algebra

/- A concrete noncompact signed seam. The old guarded convolution
vanishes on it; the true convolution is everywhere strictly negative. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Polynomial
open ATG.Cycle.Fine.Analytic
open scoped ContDiff
namespace RingPaper.GaussianControl

def bell (t : ℝ) := Real.exp (-(t^2))
def profile (t : ℝ) := Real.exp (-(t/2)) * bell t

theorem profile_pos (t : ℝ) : 0 < profile t := mul_pos (exp_pos _) (exp_pos _)

theorem bell_deriv (n : ℕ) :
    ∃ p : ℝ[X], iteratedDeriv n bell = fun x => p.eval x * bell x := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨derivative p - p * 2 * X, ?_⟩
    rw [iteratedDeriv_succ,h]
    funext x
    have d := (p.hasDerivAt x).mul (((hasDerivAt_id' x).pow 2).neg.exp)
    unfold bell
    rw [d.deriv]
    simp
    ring

theorem poly_bound (p : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |p.eval t| ≤ B * exp |t| := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,u⟩ := hp
    obtain ⟨b,hb,v⟩ := hq
    refine ⟨a+b,add_nonneg ha hb,fun t => ?_⟩
    rw [eval_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (u t) (v t))
  | monomial n a =>
    refine ⟨|a| * (n.factorial:ℝ),by positivity, fun t => ?_⟩
    have h : |t| ^ n ≤ (n.factorial:ℝ) * exp |t| := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp _ (abs_nonneg t) n)
    rw [eval_monomial,abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

theorem rapid : Rapid profile := by
  have c : ContDiff ℝ ∞ bell := (contDiff_id.pow 2).neg.exp
  refine ⟨((contDiff_id.div_const (2:ℝ)).neg.exp).mul c,1,by norm_num,?_⟩
  intro n
  obtain ⟨p,h⟩ := bell_deriv n
  obtain ⟨B,b,hb⟩ := poly_bound p
  refine ⟨B * exp 1,by positivity,fun t => ?_⟩
  have e : balance profile = bell := by
    funext x
    rw [balance,profile,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  rw [e,h,abs_mul,abs_of_pos (show 0 < bell t from exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (hb t) (show 0 ≤ bell t from (exp_pos _).le)).trans
  rw [bell, mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) b
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

def test : Signed Unit := fun _ => ⟨profile,rapid⟩

theorem no_compact (f : ℝ → ℝ) (h : ∀ t, f t ≠ 0) : ¬ HasCompactSupport f := by
  intro e
  obtain ⟨B,b⟩ := e.isCompact.bddAbove
  exact (not_le.mpr (lt_add_one B)) (b (subset_tsupport f (Function.mem_support.mpr (h (B+1)))))

theorem noncompact : ¬ HasCompactSupport ((-test) ()).val :=
  no_compact _ (fun t => neg_ne_zero.mpr (profile_pos t).ne')

theorem negative (t : ℝ) : (conv (-test) test ()).val t < 0 := by
  rw [conv_apply,product,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,inv_one,one_mul]
  change (∫ y, -profile y * profile (t-y)) < 0
  simp only [neg_mul,integral_neg,neg_lt_zero]
  have c := rapid.1.continuous
  have p (y : ℝ) := mul_pos (profile_pos y) (profile_pos (t-y))
  exact integral_pos_of_integrable_nonneg_nonzero
    (c.mul (c.comp (continuous_const.sub continuous_id)))
    (line_integrable (test ()) (test ()) t) (fun y => (p y).le) (x := 0) (p 0).ne'

theorem distinguishes : conv (-test) test ≠ convolve (-test) test := by
  have h : ¬ Cut (-test) := fun e => noncompact (e ()).1
  have old : convolve (-test) test = 0 := by simp [convolve,h]
  intro e
  have a := negative 0
  rw [e,old] at a
  exact (lt_irrefl _) a

end RingPaper.GaussianControl
