import Pad.Amplitude

/-! Support, nonnegativity and simultaneous bounds for the example. -/
set_option autoImplicit false
noncomputable section
open Real Set ATG.Cycle.Fine.Analytic
namespace Quantitative.Example

structure Fit (b T : ℝ) (E : Set ℝ) (p : Test Unit) (R : ℕ → ℝ) : Prop where
  decay : Decay b p
  nn : ∀ g x, 0 ≤ p g x
  off : ∀ g x, x ∉ E → p g x = 0
  bound : ∀ n, size b n (shift T p) ≤ R n

variable {a b c T u x r : ℝ} {E : Set ℝ} {f p q : Test Unit} {R : ℕ → ℝ}

theorem Fit.add (h : Fit b T E p R) (k : Fit b T E q R) :
    Fit b T E (p+q) (fun j => R j + R j) := by
  refine ⟨h.decay.add k.decay,fun g t => add_nonneg (h.nn g t) (k.nn g t),?_,?_⟩
  · intro g t ht
    simp only [Pi.add_apply,h.off g t ht,k.off g t ht,add_zero]
  · intro n
    exact (size_add (h.decay.shifted T) (k.decay.shifted T) n).trans
      (add_le_add (h.bound n) (k.bound n))

def cost (b c : ℝ) (j : ℕ) := exp (b*(c*16+6)) * size b j base

theorem single_fit (hb : 0 < b) (e : Icc (u-8) (u+8) ⊆ E) (hu : |u-T| ≤ c*16)
    (hx : |x-u| ≤ 6) (hr : 0 ≤ r) {v : ℝ} (hv : r ≤ v) :
    Fit b T E (single x r) (fun j => v * cost b c j) := by
  refine ⟨single_decay hb _ _,fun _ t => mul_nonneg hr (base_nn _),?_,?_⟩
  · intro g t ht
    change r * bump (-x+t) = 0
    apply mul_eq_zero_of_right
    apply bump_off
    by_contra! h
    have lt := abs_lt.mp h
    have le := abs_le.mp hx
    exact ht (e ⟨by linarith,by linarith⟩)
  intro n
  have w : shift T (single x r) = r • shift (T-x) base := by
    funext g t
    change r * base g (-x+(T+t)) = r * base g (T-x+t)
    rw [show -x+(T+t) = T-x+t by ring]
  have le : |T-x| ≤ c*16+6 := by
    rw [abs_sub_comm]
    exact (abs_sub_le x u T).trans ((add_le_add hx hu).trans_eq (add_comm _ _))
  rw [w]
  have H := base_decay hb
  refine (size_smul (H.shifted _) r n).trans ?_
  rw [abs_of_nonneg hr]
  refine mul_le_mul hv ?_ ((H.shifted _).nonneg _) (hr.trans hv)
  exact (size_shift H _ n).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le hb.le)) (H.nonneg n))

theorem pair_fit (hb : 0 < b) (e : Icc (u-8) (u+8) ⊆ E) (hu : |u-T| ≤ c*16)
    (hx : u-6 ≤ x) (hx' : x ≤ u-2) {v : ℝ} (h : |r| ≤ v) :
    Fit b T E (pair x r) (fun j => v * cost b c j + v * cost b c j) := by
  have hr := abs_le.mp h
  have hv := (abs_nonneg _).trans h
  exact (single_fit hb e hu (x:=x) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (le_max_right _ _) (max_le hr.2 hv)).add
      (single_fit hb e hu (x:=x+8) (abs_le.mpr ⟨by linarith,by linarith⟩)
        (le_max_right _ _) (max_le (by linarith : -r ≤ v) hv))

theorem build_fit (hf : Decay a f) (hb : 0 < b) (e : Icc (u-8) (u+8) ⊆ E)
    (hu : |u-T| ≤ c*16) :
    Fit b T E (build (u-6) f) (fun j => 4 * cost b c j * price a * size a 0 f) := by
  have h := amplitude_bound hf (u-6)
  have w := (pair_fit hb e hu (x:=u-6) le_rfl (by linarith)
    ((Complex.abs_re_le_norm _).trans h)).add
      (pair_fit hb e hu (x:=u-6+4) (by linarith) (by linarith)
        ((Complex.abs_im_le_norm _).trans h))
  refine ⟨w.decay,w.nn,w.off,fun j => (w.bound j).trans_eq ?_⟩
  ring

end Quantitative.Example
