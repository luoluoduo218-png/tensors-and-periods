import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local tests are bounded before taking a supremum, *then* integrated.
X carries the finite measure weighted by the product of the path pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace ATG.Cycle

structure Contact (scale marked cost weight tol : ℝ) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  Place : Type
  [places : Fintype Place]
  β : Place → ℝ
  βpos : ∀ v, 0 ≤ β v
  tests : Place → Set ℝ
  V : Place → X → ℝ
  error : Place → ℝ
  point : ∀ v x, ∀ t ∈ insert 0 (tests v), t ≤ V v x + error v
  budget : ∑ v, β v * error v ≤ tol
  integrable : Integrable (fun x => ∑ v, β v * V v x) μ
  scalePos : 0 ≤ scale
  pinMass : marked = (∑ v, β v * sSup (insert 0 (tests v))) * μ.real Set.univ
  integral : cost = scale * ∫ x, ∑ v, β v * V v x ∂μ
  weighted : weight = scale * μ.real Set.univ

theorem Contact.bound {s m c w δ : ℝ} (t : Contact s m c w δ) :
    s*m ≤ c + δ*w := by
  letI := t.places
  letI := t.meas
  letI := t.finite
  let mass := ∑ v, t.β v * sSup (insert 0 (t.tests v))
  let kernel := fun x => ∑ v, t.β v * t.V v x
  have point (x : t.X) : mass ≤ kernel x + δ := by
    apply le_trans _ (add_le_add_left t.budget (kernel x))
    unfold kernel
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (csSup_le (Set.insert_nonempty _ _) (t.point v x)) (t.βpos v)
  have h := integral_mono (μ := t.μ) (integrable_const mass)
    (t.integrable.add (integrable_const δ)) point
  simp only [Pi.add_apply] at h
  rw [integral_const,integral_add t.integrable (integrable_const δ),
    integral_const, smul_eq_mul,smul_eq_mul] at h
  unfold mass at h
  linarith only [mul_le_mul_of_nonneg_left h t.scalePos,
    congrArg (s * ·) t.pinMass, t.integral, congrArg (δ * ·) t.weighted]

end ATG.Cycle
