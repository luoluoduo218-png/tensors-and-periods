import ATG.Decay

/-! 两篇原文使用的加权半范数。全实轴与所有标签、所有低阶导数一起
取上确界。先要求集合有上界，实数的 sSup 不用来处理发散情形。 -/
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative
abbrev Test (G : Type) := G → ℝ → ℝ
variable {G : Type} {a b r : ℝ} {j k : ℕ} {f : Test G}

def sample (a : ℝ) (f : Test G) (n : ℕ) (g : G) (x : ℝ) :=
  exp (a*|x|) * |iteratedDeriv n (f g) x|

def values (a : ℝ) (k : ℕ) (f : Test G) : Set ℝ :=
  { y | ∃ n ≤ k, ∃ g x, sample a f n g x = y }

def size (a : ℝ) (k : ℕ) (f : Test G) : ℝ := sSup (values a k f)

structure Decay (a : ℝ) (f : Test G) : Prop where
  positive : 0 < a
  smooth : ∀ g, ContDiff ℝ ∞ (f g)
  finite : ∀ k, BddAbove (values a k f)

def shift (T : ℝ) (f : Test G) : Test G := fun g t => f g (T+t)

@[simp] theorem shift_zero (f : Test G) : shift 0 f = f := by
  funext g t
  simp [shift]

theorem sample_le {n : ℕ} {g : G} {x : ℝ} :
    sample a f n g x ≤ r ↔ |iteratedDeriv n (f g) x| ≤ r * exp (-a*|x|) := by
  rw [sample,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]

theorem term {n : ℕ} (h : n ≤ k) (g : G) (x : ℝ) :
    sample a f n g x ∈ values a k f := ⟨n,h,g,x,rfl⟩

theorem Decay.slower (h : Decay a f) (hb : 0 < b) (le : b ≤ a) : Decay b f := by
  refine ⟨hb,h.smooth,fun k => ?_⟩
  obtain ⟨M,hm⟩ := h.finite k
  refine ⟨M,?_⟩
  rintro _ ⟨n,hn,g,x,rfl⟩
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le (abs_nonneg x))) (abs_nonneg _)).trans (hm (term hn g x))

theorem Decay.shifted (h : Decay a f) (T : ℝ) : Decay a (shift T f) := by
  refine ⟨h.positive,fun g => (h.smooth g).comp (contDiff_const.add contDiff_id),fun k => ?_⟩
  obtain ⟨M,hm⟩ := h.finite k
  refine ⟨exp (a*|T|)*M,?_⟩
  rintro _ ⟨n,hn,g,x,rfl⟩
  have ord : |x| ≤ |T| + |T+x| := by
    simpa only [abs_neg,neg_add_cancel_left] using
      (abs_add_le (-T) (T+x))
  have e := mul_le_mul_of_nonneg_left ord h.positive.le
  rw [mul_add] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm (term hn g (T+x))) (exp_pos _).le)
  have d : iteratedDeriv n (shift T f g) x = iteratedDeriv n (f g) (T+x) :=
    congrFun (iteratedDeriv_comp_const_add n (f g) T) x
  simp only [sample,d,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (abs_nonneg _)

variable [Nonempty G]

theorem populated (a : ℝ) (k : ℕ) (f : Test G) : (values a k f).Nonempty := by
  obtain ⟨g⟩ := ‹Nonempty G›
  exact ⟨_,term (Nat.zero_le _) g 0⟩

theorem size_le (h : ∀ n ≤ k, ∀ g x,
    |iteratedDeriv n (f g) x| ≤ r * exp (-a*|x|)) : size a k f ≤ r := by
  apply csSup_le (populated ..)
  rintro _ ⟨n,hn,g,x,rfl⟩
  exact sample_le.mpr (h n hn g x)

omit [Nonempty G] in
theorem Decay.point (h : Decay a f) (hn : j ≤ k) (g : G) (x : ℝ) :
    |iteratedDeriv j (f g) x| ≤ size a k f * exp (-a*|x|) :=
  sample_le.mp (le_csSup (h.finite _) (term hn g x))

theorem Decay.nonneg (h : Decay a f) (k : ℕ) : 0 ≤ size a k f := by
  obtain ⟨g⟩ := ‹Nonempty G›
  exact (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans
    (le_csSup (h.finite _) (term (Nat.zero_le k) g 0))

theorem Decay.mono (h : Decay a f) (le : j ≤ k) : size a j f ≤ size a k f :=
  size_le fun _ i => h.point (i.trans le)

omit [Nonempty G] in
theorem Decay.at_zero (h : Decay a f) (g : G) (x : ℝ) :
    |f g x| ≤ size a 0 f * exp (-a*|x|) := by
  simpa only [iteratedDeriv_zero] using h.point (le_refl 0) g x

theorem Decay.zero_iff (h : Decay a f) (k : ℕ) : size a k f = 0 ↔ f = 0 := by
  constructor
  · intro e
    funext g x
    have b := h.point (Nat.zero_le k) g x
    simpa [e,iteratedDeriv_zero] using b
  · intro e
    apply le_antisymm _ (h.nonneg _)
    subst f
    apply size_le
    intro n hn g x
    clear hn
    have z : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
      induction n with
      | zero => exact iteratedDeriv_zero
      | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
    simp only [Pi.zero_apply,z,abs_zero,zero_mul,le_refl]

end Quantitative
