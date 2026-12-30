import ATG.LocalCost

/-! Volume I, definition int:cost, in signed real coordinates or in a
single finite orbit. A test is a number computed before any supremum.
The two possible orders at a finite place are handled separately. -/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace ATG.Cycle.Fine

/-- Bochner integral is totalized at non-integrable functions in Lean.
A divergent candidate must never turn into a zero bid. -/
def legal (H : Measure ℝ) (z : ℝ) : Prop :=
  (∀ᵐ u ∂H, u ≠ z) ∧ Integrable (kernel z) H

theorem legal_of_separation {H : Measure ℝ} [IsFiniteMeasure H] {z r : ℝ}
    (pos : 0 < r) (sep : ∀ᵐ u ∂H, r ≤ |u-z|) : legal H z := by
  refine ⟨?_,(integrable_const (1/r)).mono' ?_ ?_⟩
  · filter_upwards [sep] with u hu
    exact fun e => (lt_irrefl (0:ℝ)) (by simpa [e] using pos.trans_le hu)
  · have m : Measurable (kernel z) :=
      measurable_const.div ((continuous_id.sub continuous_const).abs.measurable)
    exact m.aestronglyMeasurable
  · filter_upwards [sep] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernel z u by unfold kernel; positivity)]
    exact div_le_div_of_nonneg_left zero_le_one pos hu

def fees (H C : Measure ℝ) (x y : ℝ) : Set ℝ :=
  {a | ∃ z, ((x < z ∧ z < y) ∨ (y < z ∧ z < x)) ∧
       legal H z ∧ legal C z ∧ a = ((∫ u, kernel z u ∂H) + ∫ u, kernel z u ∂C) / 2}

/-- H and C are pushforwards of the two nonnegative seams to the signed
real coordinate. x is the guard point after a simultaneous reflection. -/
structure AtInfinity (fee value ρ K gap : ℝ) where
  H : Measure ℝ
  C : Measure ℝ
  [finH : IsFiniteMeasure H]
  [finC : IsFiniteMeasure C]
  x : ℝ
  y : ℝ
  apart : gap ≤ |y-x|
  radius : ∀ᵐ u ∂H, |x-u| ≤ K*ρ
  separated : ∀ᵐ u ∂C, gap ≤ |u-x|
  area : H.real Set.univ ≤ K*(K*ρ)^2
  mass : C.real Set.univ ≤ K
  raw : fee = sInf (fees H C x y)
  potential : value = (∫ u, kernel x u ∂C) / 2

/-- All other active orbit points are in the closing seam. The higher
ramification term can have arbitrary size at coincident time. -/
structure AtPrime (fee value ρ K : ℝ) where
  Z : Type
  [fin : Fintype Z]
  lDivInertia : ℝ
  positive : 0 ≤ lDivInertia
  X : ℝ
  Y : ℝ
  radius : Z → ℝ
  height : ℝ
  small : height ≤ ρ
  h0 : 0 ≤ height
  cap : lDivInertia * min X Y ≤ K
  colorWeight : Z → ℝ
  nn : ∀ z, 0 ≤ colorWeight z
  extra : Z → ℝ
  ram : ∀ z, Y = radius z ∨ extra z = 0
  order : Bool
  raw : fee = height * (lDivInertia * min X Y) +
    ∑ z, colorWeight z * min (lDivInertia * min X Y)
      (if order then lDivInertia * min X (radius z)
        else lDivInertia * min Y (radius z) + extra z)
  potential : value = ∑ z, colorWeight z * (lDivInertia * min X (radius z))

variable {fee value ρ K gap : ℝ}

theorem AtInfinity.estimate (t : AtInfinity fee value ρ K gap)
    (pos : 0 < K*ρ) (h : 6*(K*ρ) < gap) :
    fee ≤ value + (K/2 + 3*K/gap^2)*(K*ρ) := by
  letI := t.finH
  letI := t.finC
  have b : BddBelow (fees t.H t.C t.x t.y) := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,_,_,_,rfl⟩
    have hn (μ : Measure ℝ) : 0 ≤ ∫ u, kernel z u ∂μ :=
      integral_nonneg (fun u => by unfold kernel; positivity)
    exact div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
  let r := K*ρ
  have p : 0 < r := pos
  have far : 6*r < gap := h
  have gap0 : 0 < gap := by linarith
  obtain ⟨z,hz,e,a⟩ := movePoint p far
    (by simpa using p.le : |t.x-t.x| ≤ r) t.apart
  have sep : ∀ᵐ u ∂t.H, r ≤ |u-z| := by
    filter_upwards [t.radius] with u hu
    have q : |t.x-u| ≤ r := hu
    linarith only [abs_sub_le z u t.x,abs_sub_comm z u,abs_sub_comm u t.x,e,q]
  have sep' : ∀ᵐ u ∂t.C, gap/2 ≤ |u-z| := by
    filter_upwards [t.separated] with u hu
    linarith only [abs_sub_le u z t.x,hu,far,a]
  have ih := legal_of_separation p sep
  have ic := legal_of_separation (half_pos gap0) sep'
  have ix := legal_of_separation gap0 t.separated
  have v := t.raw.le.trans (csInf_le b ⟨z,hz,ih,ic,rfl⟩)
  have ph : ∀ᵐ u ∂t.H, kernel z u ≤ 1/r :=
    sep.mono fun _ q => div_le_div_of_nonneg_left zero_le_one p q
  have pc : ∀ᵐ u ∂t.C, kernel z u ≤ kernel t.x u + 6*r/gap^2 := by
    filter_upwards [t.separated] with u hu
    exact sub_le_iff_le_add'.mp (le_of_abs_le (reciprocal p far a hu))
  have ii := integral_mono_ae ih.2 (integrable_const (1/r)) ph
  rw [integral_const,smul_eq_mul] at ii
  have hi := ii.trans (mul_le_mul_of_nonneg_right t.area (by positivity))
  change _ ≤ K*r^2*(1/r) at hi
  rw [show K*r^2*(1/r) = K*r by field_simp; ring] at hi
  have ci := integral_mono_ae ic.2 (ix.2.add (integrable_const (6*r/gap^2))) pc
  simp only [Pi.add_apply] at ci
  rw [integral_add ix.2 (integrable_const _),integral_const,smul_eq_mul] at ci
  have bc := mul_le_mul_of_nonneg_right t.mass (by positivity : 0 ≤ 6*r/gap^2)
  change fee ≤ value + (K/2 + 3*K/gap^2)*r
  rw [show (K/2 + 3*K/gap^2)*r = K*r/2 + K*(6*r/gap^2)/2 by ring]
  linarith only [v,t.potential,ci,hi,bc]

theorem AtPrime.estimate (t : AtPrime fee value ρ K) (hk : 0 ≤ K) :
    fee ≤ value + K*ρ := by
  letI := t.fin
  have h₁ := (mul_le_mul_of_nonneg_left t.cap t.h0).trans
    (mul_le_mul_of_nonneg_right t.small hk)
  have h₂ : (∑ z, t.colorWeight z * min (t.lDivInertia * min t.X t.Y)
      (if t.order then t.lDivInertia * min t.X (t.radius z)
        else t.lDivInertia * min t.Y (t.radius z) + t.extra z)) ≤ value := by
    refine le_trans ?_ t.potential.ge
    apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (t.nn z)
    split
    · exact min_le_right _ _
    exact clipped t.positive (t.ram z)
  linarith only [h₁,h₂,t.raw]
end ATG.Cycle.Fine
