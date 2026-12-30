import Pad.Moving
import Pad.Padding

/-! A finite two-end tradeoff at the rates used in Padding. The constants
are uniform over the two directions and all requested ratios R ≥ 1. -/
set_option autoImplicit false
noncomputable section
open Real ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
    {k : ℕ} {C : ℕ → ℝ} {f : Test G} {x : Signed G}

theorem rates (R : ℝ) (hr : 1 ≤ R) :
    exp (1/4 * |4*log R| - 4*log R/2) = R⁻¹ ∧
    exp (1/4 * |4*log R| + 4*log R/2) = R^3 := by
  have pr : 0 < R := zero_lt_one.trans_le hr
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (log_nonneg hr))]
  constructor
  · rw [show (1:ℝ)/4 * (4*log R) - 4*log R/2 = -log R by ring,exp_neg,exp_log pr]
  · rw [show (1:ℝ)/4 * (4*log R) + 4*log R/2 = ((3:ℕ):ℝ)*log R by push_cast; ring,
      exp_nat_mul,exp_log pr]

theorem Fixed.trade (I : Fixed D k C) (hf : Decay (1/4) f) (e : packet D f = D.fourier x) :
    let c := 4 * scale (1/4) 1 k C f
    ∀ R : ℝ, 1 ≤ R → ∃ y z, Allowance D x y ∧ Allowance D x z ∧
      |(seam G).μ y| ≤ c/R ∧ |(seam G).ν y| ≤ c*R^3 ∧
      |(seam G).μ z| ≤ c*R^3 ∧ |(seam G).ν z| ≤ c/R := by
  intro c R hr
  obtain ⟨v,h,_⟩ := Interpolate.moving I (by norm_num) (by norm_num) hf e
  obtain ⟨hy,uy,vy⟩ := h (4*log R)
  obtain ⟨hz,uz,vz⟩ := h (-(4*log R))
  obtain ⟨m,n⟩ := rates R hr
  rw [m,← div_eq_mul_inv] at uy
  rw [n] at vy
  rw [abs_neg,neg_div,sub_neg_eq_add,n] at uz
  rw [abs_neg,neg_div,← sub_eq_add_neg,m,← div_eq_mul_inv] at vz
  exact ⟨_,_,hy,hz,uy,vy,uz,vz⟩

theorem two_end_trade (H : VolumeI D) :
    ∃ k c, 0 ≤ c ∧ ∀ x : Signed G,
      let m := c * paperSize (1/4) k (balancedTest x)
      ∀ R : ℝ, 1 ≤ R → ∃ y z, Allowance D x y ∧ Allowance D x z ∧
        |(seam G).μ y| ≤ m/R ∧ |(seam G).ν y| ≤ m*R^3 ∧
        |(seam G).μ z| ≤ m*R^3 ∧ |(seam G).ν z| ≤ m/R := by
  obtain ⟨k,C,I⟩ := H.fixed
  refine ⟨k,4 * (factor 1 (1/2) * |C 0|),?_,?_⟩
  · rw [exact_factor]
    positivity
  intro x
  dsimp only
  rw [mul_assoc (4:ℝ)]
  exact I.trade (input_decay x) (packet_balanced D x)

end Quantitative
