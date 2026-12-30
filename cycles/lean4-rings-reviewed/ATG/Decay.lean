import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Vol. I, definition of a signed seam. Each colour has a common
exponential rate for all derivatives of the balanced function. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace ATG.Cycle.Fine.Analytic

def balance (f : ℝ → ℝ) (t : ℝ) := exp (t/2) * f t

def Rapid (f : ℝ → ℝ) :=
  ContDiff ℝ ∞ f ∧ ∃ a : ℝ, 1/2 < a ∧ ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℝ, |iteratedDeriv n (balance f) t| ≤ B * exp (-a*|t|)

theorem balanced {f} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (balance f) :=
  (contDiff_id.div_const (2:ℝ)).exp.mul h

theorem rapidCompact {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (s : HasCompactSupport f) : Rapid f := by
  have k (n) : HasCompactSupport (iteratedDeriv n (balance f)) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact s.mul_left
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine ⟨h,1,by norm_num,?_⟩
  intro n
  let g := iteratedDeriv n (balance f)
  have c : Continuous g := (balanced h).continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  have cg : HasCompactSupport (fun x => g x * exp |x|) := (k n).mul_right
  obtain ⟨B,b⟩ := cg.exists_bound_of_continuous (c.mul continuous_id.abs.rexp)
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro t
  have u := (b t).trans (le_abs_self _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] at u
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr u

theorem rapidAdd {f g} (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) := by
  obtain ⟨s,a,pa,p⟩ := hf
  obtain ⟨t,b,pb,q⟩ := hg
  refine ⟨s.add t,min a b,lt_min pa pb,?_⟩
  intro n
  obtain ⟨B,hB,u⟩ := p n
  obtain ⟨C,hC,v⟩ := q n
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro x
  have e : balance (f+g) = balance f + balance g := by ext; simp [balance,mul_add]
  rw [e,iteratedDeriv_add ((balanced s).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((balanced t).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,add_mul]
  apply (abs_add_le _ _).trans
  exact add_le_add ((u x).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) (abs_nonneg _))) hB))
    ((v x).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b)) (abs_nonneg _))) hC))

theorem rapidNeg {f} (hf : Rapid f) : Rapid (-f) := by
  obtain ⟨s,a,pa,p⟩ := hf
  refine ⟨s.neg,a,pa,?_⟩
  intro n
  obtain ⟨B,hB,u⟩ := p n
  refine ⟨B,hB,?_⟩
  intro x
  have e : balance (-f) = fun x => -(balance f x) := by ext; simp [balance]
  rw [e,iteratedDeriv_neg,abs_neg]
  exact u x

theorem rapidScale {f} (h : Rapid f) (c : ℝ) : Rapid (c • f) := by
  obtain ⟨s,a,pa,p⟩ := h
  refine ⟨contDiff_const.mul s,a,pa,?_⟩
  intro n
  obtain ⟨B,hB,u⟩ := p n
  refine ⟨|c| * B,mul_nonneg (abs_nonneg _) hB,?_⟩
  intro x
  have e : balance (c • f) = fun y => c * balance f y := by
    ext; simp [balance,mul_left_comm]
  rw [e,iteratedDeriv_const_mul
    ((balanced s).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u x) (abs_nonneg _)

def functions : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Rapid f}
  add_mem' := rapidAdd
  zero_mem' := rapidCompact contDiff_const HasCompactSupport.zero
  smul_mem' c _ h := rapidScale h c

abbrev Line := ↥functions
abbrev Signed (G : Type) := G → Line

theorem expTail {a : ℝ} (p : 0 < a) : Integrable (fun x : ℝ => exp (-a*|x|)) := by
  have l : IntegrableOn (fun x : ℝ => exp (-a*|x|)) (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic p 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_mul_neg]
  have r : IntegrableOn (fun x : ℝ => exp (-a*|x|)) (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  simpa [Set.Iic_union_Ioi] using l.union r

def twisted (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := exp (s*x) * f x

theorem Line.integral (f : Line) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (twisted s f.val) := by
  have r : Rapid f.val := f.property
  obtain ⟨c,a,pa,h⟩ := r
  obtain ⟨B,hB,b⟩ := h 0
  refine ((expTail (sub_pos.mpr pa)).const_mul B).mono'
    ((continuous_const.mul continuous_id).rexp.mul c.continuous).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro t
  have d := b t
  rw [iteratedDeriv_zero,balance,abs_mul,abs_of_pos (exp_pos _)] at d
  have order : (s-1/2)*t + (-a*|t|) ≤ -(a-1/2)*|t| := by
    have e := le_of_abs_le (show |(s-1/2)*t| ≤ 1/2*|t| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hs.1,hs.2]))
        (abs_nonneg _))
    linarith
  rw [Real.norm_eq_abs,twisted,abs_mul,abs_of_pos (exp_pos _),
    show s*t = (s-1/2)*t + t/2 by ring,exp_add,mul_assoc]
  apply (mul_le_mul_of_nonneg_left d (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr order) hB

def moment (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Line →+ ℝ where
  toFun := fun f => ∫ x, twisted s f.val x
  map_zero' := by simp [twisted]
  map_add' := by
    intro f g
    change (∫ x, exp (s*x) * (f.val x + g.val x)) = _
    simp_rw [mul_add]
    exact integral_add (Line.integral f hs) (Line.integral g hs)

def average (G : Type) [Fintype G] (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Signed G →+ ℝ where
  toFun := fun f => (Fintype.card G:ℝ)⁻¹ * ∑ g, moment s hs (f g)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib,mul_add]

end ATG.Cycle.Fine.Analytic
