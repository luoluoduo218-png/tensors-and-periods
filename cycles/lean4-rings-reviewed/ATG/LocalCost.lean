import ATG.Contact
import Mathlib.Tactic.FieldSimp

/-! Metric and integral estimates used in the local guard. The finite
measures at infinity represent the two seams pushed to the signed real
coordinate. The coordinate map and support estimates are inputs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Finset
namespace ATG.Cycle

theorem movePoint {x y s r D : ℝ} (r0 : 0 < r) (gap : 6*r < D)
    (close : |x-s| ≤ r) (far : D ≤ |y-s|) :
    ∃ z, ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) ∧ |z-x| = 2*r ∧ |z-s| ≤ 3*r := by
  have h : 2*r < |y-x| := by linarith [abs_sub_le y x s]
  by_cases e : x ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    have a : |x + 2*r - x| = 2*r := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    exact ⟨x+2*r,Or.inl ⟨by linarith,by linarith⟩,a,by linarith [abs_sub_le (x+2*r) x s]⟩
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge e))] at h
    have a : |x - 2*r - x| = 2*r := by rw [abs_of_neg (by linarith)]; ring
    exact ⟨x-2*r,Or.inr ⟨by linarith,by linarith⟩,a,by linarith [abs_sub_le (x-2*r) x s]⟩

theorem reciprocal {u z s r D : ℝ} (r0 : 0 < r) (gap : 6*r < D)
    (close : |z-s| ≤ 3*r) (far : D ≤ |u-s|) :
    abs (1 / |u-z| - 1 / |u-s|) ≤ 6*r / D^2 := by
  have d0 : 0 < D := by linarith
  have h : D/2 ≤ |u-z| := by linarith [abs_sub_le u z s]
  have diff : abs (|u-s| - |u-z|) ≤ 3*r := by
    apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
    rwa [show u-s-(u-z) = z-s by ring]
  have e : 1 / |u-z| - 1 / |u-s| = (|u-s| - |u-z|) / (|u-z| * |u-s|) := by
    have h₁ : 0 < |u-z| := by linarith
    have h₂ : 0 < |u-s| := by linarith
    field_simp
  rw [e,abs_div,abs_of_nonneg (mul_nonneg (abs_nonneg (u-z)) (abs_nonneg (u-s)))]
  refine (div_le_div₀ (by positivity) diff (by positivity : 0 < D/2*D)
    (mul_le_mul h far (by linarith) (abs_nonneg _))).trans (le_of_eq ?_)
  field_simp
  ring

def kernel (z u : ℝ) := 1 / |u-z|

theorem archimedean (H C : Measure ℝ) [IsFiniteMeasure H] [IsFiniteMeasure C]
    {x y s r D L B : ℝ} (r0 : 0 < r) (gap : 6*r < D)
    (close : |x-s| ≤ r) (far : D ≤ |y-s|)
    (small : ∀ᵐ u ∂H, |x-u| ≤ r) (sep : ∀ᵐ u ∂C, D ≤ |u-s|)
    (mh : H.real Set.univ ≤ L*r^2) (mc : C.real Set.univ ≤ B)
    (ih : ∀ z, |z-x| = 2*r → Integrable (kernel z) H)
    (ic : ∀ z, |z-s| ≤ 3*r → Integrable (kernel z) C) :
    ∃ z, ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) ∧
      ((∫ u, kernel z u ∂H) + ∫ u, kernel z u ∂C) / 2 ≤
      (∫ u, kernel s u ∂C) / 2 + (L/2 + 3*B/D^2)*r := by
  obtain ⟨z,hz,e,a⟩ := movePoint r0 gap close far
  refine ⟨z,hz,?_⟩
  have ph : ∀ᵐ u ∂H, kernel z u ≤ 1/r := by
    filter_upwards [small] with u hu
    apply div_le_div_of_nonneg_left zero_le_one r0
    rw [abs_sub_comm u z]
    linarith [abs_sub_le z u x, abs_sub_comm x u]
  have pc : ∀ᵐ u ∂C, kernel z u ≤ kernel s u + 6*r/D^2 := by
    filter_upwards [sep] with u hu
    exact (sub_le_iff_le_add'.mp (le_of_abs_le (reciprocal r0 gap a hu)))
  have h := integral_mono_ae (ih z e) (integrable_const (1/r)) ph
  rw [integral_const,smul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right mh (by positivity))
  rw [show L*r^2*(1/r) = L*r by field_simp; ring] at h'
  have i := ic s (by simp; linarith)
  have c := integral_mono_ae (ic z a) (i.add (integrable_const (6*r/D^2))) pc
  simp only [Pi.add_apply] at c
  rw [integral_add i (integrable_const _),integral_const,smul_eq_mul] at c
  have bc := mul_le_mul_of_nonneg_right mc (by positivity : 0 ≤ 6*r/D^2)
  rw [show (L/2 + 3*B/D^2)*r = L*r/2 + B*(6*r/D^2)/2 by ring]
  linarith only [c,h',bc]

/-- At a finite place even if the ordered test uses y as its reference
and y,z have equal time (arbitrary higher ramification), the cap suffices. -/
theorem clipped {l X Y Z extra : ℝ} (hl : 0 ≤ l) (h : Y = Z ∨ extra = 0) :
    min (l * min X Y) (l * min Y Z + extra) ≤ l * min X Z := by
  rcases h with h | rfl
  · rw [h]; exact min_le_left _ _
  · rw [add_zero]
    rcases le_total X Z with hx | hx
    · rw [min_eq_left hx]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hl)
    · rw [min_eq_right hx]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hl)
end ATG.Cycle
