import Pad.Tail

/-! Translation in both endpoints at once, with the original normalized
average and the actual twisted Lebesgue integrals of the seam. -/
set_option autoImplicit false
noncomputable section
open Real Set Finset MeasureTheory ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G : Type} {b s T R : ℝ} {P : Test G} {W : Set ℝ}

theorem translated (h : Decay b P) (hb : 1/2 < b) (s T : ℝ) (g : G) (x : ℝ) :
    twisted s (seamOf P h hb g).val (T+x) =
      exp ((s-1/2)*T) * exp ((s-1/2)*x) * shift T P g x := by
  rw [twisted,seamOf_value,shift,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem majorant (h : Decay b P) (hb : 1/2 < b) (s T : ℝ) (g : G) (x : ℝ) :
    |twisted s (seamOf P h hb g).val (T+x)| ≤
      exp ((s-1/2)*T) * size b 0 (shift T P) * envelope b (s-1/2) x := by
  rw [translated,abs_mul,abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),envelope]
  exact (mul_le_mul_of_nonneg_left ((h.shifted T).at_zero g x)
    (mul_pos (exp_pos _) (exp_pos _)).le).trans_eq (by ring)

theorem moment_bound (h : Decay b P) (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1)
    (g : G) (hw : ∀ x, P g (T+x) ≠ 0 → x ∈ W) :
    |moment s hs (seamOf P h hb g)| ≤
      (∫ x in W, envelope b (s-1/2) x) * exp ((s-1/2)*T) * size b 0 (shift T P) := by
  let q := seamOf P h hb g
  let m := exp ((s-1/2)*T) * size b 0 (shift T P)
  have hi := ((Line.integral q hs).comp_add_left T).abs
  have hj := (tail_integrable (inside hb hs)).const_mul m
  have hz (x : ℝ) (hx : x ∉ W) : twisted s q.val (T+x) = 0 := by
    have ht : P g (T+x) = 0 := by_contra fun H => hx (hw x H)
    simp only [q,translated,shift,ht,mul_zero]
  change |∫ t, twisted s q.val t| ≤ _
  rw [← integral_add_left_eq_self (twisted s q.val) T,←
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono hi.integrableOn hj.integrableOn (fun x =>
    majorant h hb s T g x)).trans_eq ?_
  rw [integral_const_mul]
  dsimp [m]
  ring

variable [Fintype G] [Nonempty G]

theorem mean_bound {x : Signed G} (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ g, |moment s hs (x g)| ≤ R) :
    |average G s hs x| ≤ R := by
  change |(Fintype.card G:ℝ)⁻¹ * ∑ g, moment s hs (x g)| ≤ R
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card G:ℝ)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    (sum_le_card_nsmul univ (fun g => |moment s hs (x g)|) R (fun g _ => h g))

theorem domain_bound (h : Decay b P) (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1)
    (hw : ∀ g x, P g (T+x) ≠ 0 → x ∈ W) :
    |average G s hs (seamOf P h hb)| ≤
      (∫ x in W, envelope b (s-1/2) x) * exp ((s-1/2)*T) * size b 0 (shift T P) :=
  mean_bound hs (fun g => moment_bound h hb hs g (hw g))

theorem whole_bound (h : Decay b P) (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1) (T : ℝ) :
    |average G s hs (seamOf P h hb)| ≤
      factor b (s-1/2) * exp ((s-1/2)*T) * size b 0 (shift T P) := by
  simpa only [setIntegral_univ,tail_integral (inside hb hs)] using
    domain_bound (T:=T) (W:=Set.univ) h hb hs (fun _ _ _ => Set.mem_univ _)

end Quantitative
