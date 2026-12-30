import Pad.Joint
import Pad.ShiftWidth
import Pad.Polynomial

/-! Bound the change in the matching value when one packet is removed.
The energy changes quadratically in the small bound. -/
set_option autoImplicit false
noncomputable section
open Real Finset ATG ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}
    {r δ : ℝ} {x : Edge n → Signed G} {i : Edge n}
    {y : Signed G} {v : Edge n → ℝ}

theorem energy_norm (D : Spectrum G Ω) (y : Signed G) :
    quadratic D y = packetNorm D y ^ 2 / 2 := by
  rw [packetNorm,sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  rfl

theorem energy_bound (p : packetNorm D y ≤ r) :
    |quadratic D y| ≤ r^2 / 2 := by
  rw [energy_norm,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) p _) (by norm_num)

theorem energy_zero (h : D.fourier y = 0) : quadratic D y = 0 := by
  simp [quadratic,h,Spectral.hs]

def cap (r : ℝ) := 1+6*r+r^2
def variation (n : ℕ) (r : ℝ) := sensitivity (prev n) (cap r) * (2+r)

theorem cap_ge (hr : 0 ≤ r) : 1 ≤ cap r := by unfold cap; nlinarith [sq_nonneg r]

theorem variation_nn (n : ℕ) (hr : 0 ≤ r) : 0 ≤ variation n r := by
  have pos := zero_le_one.trans (cap_ge hr)
  unfold variation sensitivity
  positivity

theorem nearby (hδ : 0 ≤ δ) (le : δ ≤ r) (p : ∀ j, packetNorm D (x j) ≤ r)
    (q : packetNorm D (x i) ≤ δ) (hv : Around r δ v) (hy : D.fourier y = 0) :
    |intrinsic D (flat n r) x - intrinsic D v (Function.update x i y)| ≤ variation n r * δ := by
  have hr := hδ.trans le
  have ge : 6*r+1 ≤ cap r := by unfold cap; nlinarith [sq_nonneg r]
  have b (j) : |quadratic D (x j)| ≤ cap r := by
    apply (energy_bound (p j)).trans
    unfold cap
    nlinarith [sq_nonneg r]
  have ds : 0 ≤ (2+r)*δ := by positivity
  rw [variation,mul_assoc]
  apply matching_bound (prev n) (cap_ge hr) ds
  · intro j
    change |4*r+1| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith
  · exact b
  · exact fun j => (hv.bounded le hr j).trans ge
  · intro j
    by_cases w : j = i
    · subst j
      rw [Function.update_self,energy_zero hy,abs_zero]
      exact zero_le_one.trans (cap_ge hr)
    rw [Function.update_of_ne w]
    exact b j
  · intro j
    exact (hv j).trans (by nlinarith [mul_nonneg hr hδ])
  · intro j
    by_cases w : j = i
    · subst j
      rw [Function.update_self,energy_zero hy,sub_zero]
      apply (energy_bound q).trans
      nlinarith [mul_le_mul_of_nonneg_right le hδ]
    rw [Function.update_of_ne w,sub_self,abs_zero]
    exact ds

end Quantitative
