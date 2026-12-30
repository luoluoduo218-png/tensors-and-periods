import Pad.Limits

/-! The constant used for Padding comes from a single half-line.
Both orientations and both endpoint coefficients are explicit. -/
set_option autoImplicit false
noncomputable section
open Real Set MeasureTheory ATG.Cycle.Fine.Analytic
namespace Quantitative

/-- Constant on a ray whose nearest point has distance one. -/
def rayFactor (b u : ℝ) (d : Bool) :=
  if d then exp (-(b+u))/(b+u) else exp (-(b-u))/(b-u)

def worst (b : ℝ) := exp (-(b-1/2))/(b-1/2)

variable {b u s : ℝ} {d : Bool}

theorem ray_integral (h : |u| < b) (d : Bool) :
    (∫ t in ray d 0, envelope b u t) = rayFactor b u d := by
  cases d
  · simp only [ray,Bool.false_eq_true,if_false,zero_add,integral_Ici_eq_integral_Ioi,
      right_tail h zero_le_one,mul_one,rayFactor]
  · simp only [ray,if_true,zero_sub,left_tail h (neg_nonpos.mpr zero_le_one),
      mul_neg_one,rayFactor]

theorem worst_pos (hb : 1/2 < b) : 0 < worst b :=
  div_pos (exp_pos _) (sub_pos.mpr hb)

theorem ray_le (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1) (d : Bool) :
    rayFactor b (s-1/2) d ≤ worst b := by
  have w (x : ℝ) (h : b-1/2 ≤ x) : exp (-x)/x ≤ worst b :=
    div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg h)) (sub_pos.mpr hb) h
  cases d
  · exact w _ (by linarith [hs.2])
  · exact w _ (by linarith [hs.1])

theorem ray_numbers :
    rayFactor 1 (0-1/2) true = 2 * exp (-(1/2)) ∧
    rayFactor 1 (1-1/2) true = (2/3) * exp (-(3/2)) ∧
    rayFactor 1 (0-1/2) false = (2/3) * exp (-(3/2)) ∧
    rayFactor 1 (1-1/2) false = 2 * exp (-(1/2)) := by
  norm_num [rayFactor]
  ring_nf
  norm_num

theorem worst_one : worst 1 = 2 * exp (-(1/2)) := by
  unfold worst
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  ring

theorem strict_gain : worst 1 < factor 1 (1/2) := by
  rw [worst_one,exact_factor]
  linarith [exp_lt_one_iff.mpr (show -(1/2:ℝ) < 0 by norm_num)]

variable {G : Type} [Group G] [Fintype G] {a T : ℝ} {k : ℕ}
  {C : ℕ → ℝ} {f P : Test G}

theorem Output.on_ray (h : Output a b T (ray d T) k C f P) (hb : 1/2 < b)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |average G s hs (h.toSeam hb)| ≤
      rayFactor b (s-1/2) d * exp ((s-1/2)*T) * size b 0 (shift T P) := by
  rw [← ray_integral (inside hb hs)]
  apply domain_bound h.smoothDecay hb hs
  intro g x hx
  have p : T+x ∈ ray d T := h.supported g (subset_tsupport _ hx)
  cases d
  · change T+1 ≤ T+x at p
    change 0+1 ≤ x
    linarith
  · change T+x ≤ T-1 at p
    change x ≤ 0-1
    linarith

theorem Output.at_center (h : Output a b 0 (ray d 0) k C f P)
    (hf : Decay a f) (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1) :
    |average G s hs (h.toSeam hb)| ≤ worst b * |C 0| * paperSize a k f := by
  have hi := h.on_ray hb hs
  have hj := h.bound hf
  simp only [mul_zero,abs_zero,exp_zero,mul_one] at hi hj
  rw [mul_assoc]
  exact hi.trans (mul_le_mul (ray_le hb hs d) hj
    ((h.smoothDecay.shifted 0).nonneg 0) (worst_pos hb).le)

end Quantitative
