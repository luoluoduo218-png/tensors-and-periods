import Conv.Agreement
set_option autoImplicit false
noncomputable section
open Real Quantitative
open ATG.Cycle.Fine.Analytic
namespace RingPaper

theorem admissible_iff {G : Type} [Fintype G] [Nonempty G] (p : G → ℝ → ℝ) :
    (∃ d : ℝ, 1/2 < d ∧ Decay d (fun g => balance (p g))) ↔
    ∃ a : Signed G, ∀ g, (a g).val = p g := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨seamOf _ h hd,fun g => ?_⟩
    funext t
    change exp (-(t/2)) * balance (p g) t = p g t
    rw [balance,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  · rintro ⟨a,ha⟩
    simp_rw [← ha]
    exact full_rate a

end RingPaper
