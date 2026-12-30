import ATG.PacketSpace
import ATG.Fine
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Actual truncation in the representative norm, simultaneously for every
derivative up to the (unspecified) finite order required by interpolation. -/
set_option autoImplicit false
noncomputable section
open Finset Real Filter Topology
open scoped ContDiff
namespace ATG.Cycle.Fine.Analytic

def bump (x : ℝ) := smoothTransition (2+x) * smoothTransition (2-x)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_off {x : ℝ} (h : 2 ≤ |x|) : bump x = 0 := by
  rcases le_abs.mp h with t|t
  · simp [bump,smoothTransition.zero_of_nonpos (show 2-x ≤ 0 by linarith)]
  · simp [bump,smoothTransition.zero_of_nonpos (show 2+x ≤ 0 by linarith)]

theorem bump_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv n bump x| ≤ C := by
  have s (i : ℕ) : HasCompactSupport (iteratedDeriv i bump) := by
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
      intro x hx
      exact bump_off (le_of_not_gt (fun h => hx (abs_le.mp h.le)))
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨C,u⟩ := (s n).exists_bound_of_continuous
    (bump_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))
  exact ⟨|C|,abs_nonneg _,fun x => (u x).trans (le_abs_self _)⟩

def rad (m : ℕ) := (m:ℝ)+1
theorem rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity
def mask (m : ℕ) (x : ℝ) := bump ((rad m)⁻¹*x)
theorem mask_smooth (m : ℕ) : ContDiff ℝ ∞ (mask m) :=
  bump_smooth.comp (contDiff_const.mul contDiff_id)

theorem mask_core (m : ℕ) (x : ℝ) (hx : |x| < rad m) : mask m x = 1 := by
  have h : |(rad m)⁻¹*x| ≤ 1 := by
    rw [abs_mul,abs_inv,abs_of_pos (rad_pos _),← div_eq_inv_mul]
    exact (div_le_one (rad_pos _)).mpr hx.le
  obtain ⟨l,r⟩ := abs_le.mp h
  simp [mask,bump,smoothTransition.one_of_one_le (show 1 ≤ 2+(rad m)⁻¹*x by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 2-(rad m)⁻¹*x by linarith)]

theorem mask_compact (m : ℕ) : HasCompactSupport (mask m) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=-(2*rad m)) (b:=2*rad m))
  intro x hx
  apply bump_off
  rw [abs_mul,abs_inv,abs_of_pos (rad_pos _),← div_eq_inv_mul,le_div_iff₀ (rad_pos _)]
  exact le_of_not_gt fun h => hx (abs_le.mp h.le)

theorem mask_uniform (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, |iteratedDeriv n (mask m) x| ≤ C := by
  obtain ⟨C,h,hC⟩ := bump_bound n
  refine ⟨C,h,?_⟩
  intro m x
  unfold mask
  rw [iteratedDeriv_comp_const_mul
    (bump_smooth.of_le (WithTop.coe_le_coe.mpr le_top)),abs_mul,abs_pow,abs_inv,
    abs_of_pos (rad_pos _)]
  have le := inv_le_one_of_one_le₀ (show 1 ≤ rad m by simp [rad])
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (inv_nonneg.mpr
    (rad_pos _).le) le)).trans (hC _)

theorem balanced_uniform (f : Line) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |iteratedDeriv n (balance f.val) x| ≤ C * exp (-(1/2)*|x|) := by
  obtain ⟨_,d,h,u⟩ := (show Rapid f.val from f.property)
  obtain ⟨B,p,w⟩ := u n
  exact ⟨B,p,fun x => (w x).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.le) (abs_nonneg _))) p)⟩

theorem uniform_product (f : Line) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m x,
    |iteratedDeriv n (fun y => mask m y * balance f.val y) x| ≤ C * exp (-(1/2)*|x|) := by
  choose A p a using mask_uniform
  choose B q b using balanced_uniform f
  refine ⟨∑ i ∈ range (n+1), (n.choose i:ℝ)*A i*B (n-i),
    sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (p _)) (q _)),?_⟩
  intro m x
  have h := norm_iteratedFDeriv_mul_le (mask_smooth m)
    (balanced (show Rapid f.val from f.property).1) x
    (n:=n) (WithTop.coe_le_coe.mpr le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at h
  apply h.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc _ (B _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (a _ _ _) (by positivity)) (b _ _)
    (abs_nonneg _) (mul_nonneg (by positivity) (p _))

variable {G : Type}
def trim (m : ℕ) (a : Signed G) : Signed G := fun g =>
  ⟨fun x => mask m x * (a g).val x,rapidCompact ((mask_smooth m).mul (smooth a g))
    (mask_compact m).mul_right⟩

theorem remainder (a : Signed G) (g : G) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, |iteratedDeriv n (balance ((a-trim m a) g).val) x| ≤
      (C * exp (-(1/4)*rad m)) * exp (-(1/4)*|x|) := by
  obtain ⟨A,p,u⟩ := balanced_uniform (a g) n
  obtain ⟨B,q,v⟩ := uniform_product (a g) n
  refine ⟨A+B,add_nonneg p q,?_⟩
  intro m x
  let f := balance (a g).val
  let t := fun y => mask m y * f y
  have s : ContDiff ℝ ∞ f := balanced (smooth a g)
  have e : balance ((a-trim m a) g).val = f - t := by
    ext y
    change exp (y/2) * ((a g).val y - mask m y * (a g).val y) = _
    simp only [Pi.sub_apply,t,f,balance]
    ring
  rw [e,iteratedDeriv_sub (s.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (((mask_smooth m).mul s).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rcases lt_or_ge |x| (rad m) with h|h
  · have same : f =ᶠ[𝓝 x] t := by
      filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with y hy
      rw [show t y = mask m y * f y by rfl,mask_core m y hy,one_mul]
    rw [same.iteratedDeriv_eq n,sub_self,abs_zero]
    positivity
  · apply (abs_sub _ _).trans
    apply (add_le_add (u x) (v m x)).trans
    rw [← add_mul,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (add_nonneg p q)

def Effective (a : Signed G) := ∀ g x, 0 ≤ (a g).val x
variable {n : ℕ}
def Supported (i : Edge n) (a : Signed G) :=
  Effective a ∧ ∀ g x, 0 < (a g).val x → if i = close n then x ≤ -1 else 1 ≤ x

variable [Group G] [Fintype G]

theorem trim_half {i : Edge n} {a : Signed G} (ha : Supported i a) (m : ℕ) :
    half (seam G) i (trim m a) := by
  have nn (x : ℝ) : 0 ≤ mask m x :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hc : Cut (trim m a) := fun g => ⟨(mask_compact m).mul_right,fun x =>
    mul_nonneg (nn x) (ha.1 g x)⟩
  obtain ⟨l,r,w⟩ := (mass_spec G).compact _ hc
  have old (g : G) (x : ℝ) (h : 0 < (seam G).val (trim m a) x g) :=
    ha.2 g x (pos_of_mul_pos_right (show 0 < mask m x * (a g).val x from h) (nn x))
  unfold half
  split
  · rename_i h
    exact ⟨hc,l,fun x g p => ⟨(w _ _ p).1,by simpa only [if_pos h] using old g x p⟩⟩
  · rename_i h
    exact ⟨hc,r,fun x g p => ⟨by simpa only [if_neg h] using old g x p,(w _ _ p).2⟩⟩

omit [Group G] in
theorem tail_bound (a : Signed G) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, Jet k (a - trim m a) (C * exp (-(1/4)*rad m)) := by
  choose B _ b using fun j : G × Fin (k+1) => remainder a j.1 j.2.val
  obtain ⟨C,h,u⟩ := widen B
  refine ⟨C,h,fun m => ⟨by positivity,?_⟩⟩
  intro g j hj t
  exact (b (g,⟨j,by omega⟩) m t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (u _) (exp_pos _).le) (exp_pos _).le)

theorem Control.truncate {Ω : Type} {D : Spectrum G Ω} (B : Control D)
    (i : Edge n) (a : Signed G) (ha : Supported i a) :
    ∃ f : ℕ → Signed G, (∀ m, half (seam G) i (f m)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ m, ‖B.P (a - f m)‖ ≤ e m := by
  obtain ⟨C,_,h⟩ := tail_bound a B.k
  refine ⟨fun m => trim m a,trim_half ha,fun m => C * exp (-(1/4)*rad m),?_,fun m => B.cost (h m)⟩
  have hrad : Tendsto rad atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp [rad]) tendsto_natCast_atTop_atTop
  have lim := tendsto_exp_atBot.comp
    (hrad.const_mul_atTop_of_neg (show -(1/4:ℝ) < 0 by norm_num))
  simpa only [mul_zero,Function.comp_def] using lim.const_mul C

end ATG.Cycle.Fine.Analytic
