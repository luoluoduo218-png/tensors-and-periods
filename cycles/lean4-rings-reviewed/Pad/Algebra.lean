import Pad.Written

/-! Elementary rules for weighted tests used by the nonzero regression
example. In particular no interpolation assumption is used here. -/
set_option autoImplicit false
noncomputable section
open Real
open scoped ContDiff
namespace Quantitative

variable {G : Type} {a : ℝ} {f p : Test G} {k n : ℕ}

theorem sample_add (hf : Decay a f) (hp : Decay a p) (n : ℕ) (g : G) (x : ℝ) :
    sample a (f+p) n g x ≤ sample a f n g x + sample a p n g x := by
  unfold sample
  change exp _ * |iteratedDeriv n (f g + p g) x| ≤ _
  rw [iteratedDeriv_add ((hf.smooth g).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((hp.smooth g).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le

theorem sample_smul (h : Decay a f) (r : ℝ) (n : ℕ) (g : G) (x : ℝ) :
    sample a (r • f) n g x = |r| * sample a f n g x := by
  unfold sample
  change exp _ * |iteratedDeriv n (fun t => r * f g t) x| = _
  rw [iteratedDeriv_const_mul ((h.smooth g).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffAt,abs_mul,mul_left_comm]

theorem Decay.add (hf : Decay a f) (hp : Decay a p) : Decay a (f+p) := by
  refine ⟨hf.positive,fun g => (hf.smooth g).add (hp.smooth g),fun k => ?_⟩
  refine ⟨size a k f + size a k p,?_⟩
  rintro _ ⟨n,hn,g,x,rfl⟩
  exact (sample_add hf hp n g x).trans (add_le_add
    (le_csSup (hf.finite k) (term hn g x)) (le_csSup (hp.finite k) (term hn g x)))

theorem Decay.smul (h : Decay a f) (r : ℝ) : Decay a (r • f) := by
  refine ⟨h.positive,fun g => contDiff_const.mul (h.smooth g),fun k => ?_⟩
  refine ⟨|r| * size a k f,?_⟩
  rintro _ ⟨n,hn,g,x,rfl⟩
  rw [sample_smul h]
  exact mul_le_mul_of_nonneg_left (le_csSup (h.finite k) (term hn g x)) (abs_nonneg _)

variable [Nonempty G]

theorem size_add (hf : Decay a f) (hp : Decay a p) (k : ℕ) :
    size a k (f+p) ≤ size a k f + size a k p := by
  apply csSup_le (populated ..)
  rintro _ ⟨n,hn,g,x,rfl⟩
  exact (sample_add hf hp n g x).trans (add_le_add
    (le_csSup (hf.finite k) (term hn g x)) (le_csSup (hp.finite k) (term hn g x)))

theorem size_smul (h : Decay a f) (r : ℝ) (k : ℕ) :
    size a k (r • f) ≤ |r| * size a k f := by
  apply csSup_le (populated ..)
  rintro _ ⟨n,hn,g,x,rfl⟩
  rw [sample_smul h]
  exact mul_le_mul_of_nonneg_left (le_csSup (h.finite k) (term hn g x)) (abs_nonneg _)

theorem size_shift (h : Decay a f) (t : ℝ) (k : ℕ) :
    size a k (shift t f) ≤ exp (a*|t|) * size a k f := by
  apply csSup_le (populated ..)
  rintro _ ⟨n,hn,g,x,rfl⟩
  have ord : |x| ≤ |t| + |t+x| := by
    simpa only [abs_neg,neg_add_cancel_left] using abs_add_le (-t) (t+x)
  have e := mul_le_mul_of_nonneg_left ord h.positive.le
  rw [mul_add] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_csSup (h.finite k) (term hn g (t+x))) (exp_pos _).le)
  have d : iteratedDeriv n (shift t f g) x = iteratedDeriv n (f g) (t+x) :=
    congrFun (iteratedDeriv_comp_const_add n (f g) t) x
  simp only [sample,d,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (abs_nonneg _)

end Quantitative
