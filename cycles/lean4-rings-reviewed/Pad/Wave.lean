import Pad.Algebra
import Pad.Obstruction

/-! A single genuine nonzero Fourier moment. This regression test uses
no Artin or Vol. I assumptions. Its frequency is π/8, so translation
by 4 rotates a Fourier coefficient by a quarter turn. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ATG.Cycle.Fine.Analytic
open scoped ContDiff
namespace Quantitative.Example
open Obstruction

def freq := Real.pi / 8
def spin (t : ℝ) := Complex.exp ((↑(freq*t) : ℂ) * Complex.I)
def wave (f : Test Unit) (t : ℝ) := spin t * (f () t : ℂ)
def coeff (f : Test Unit) := ∫ t, wave f t
def base : Test Unit := fun _ => bump

theorem spin_norm (t : ℝ) : ‖spin t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by
  simp only [spin,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem spin_quarter : spin 4 = Complex.I := by
  rw [spin,freq,show Real.pi/8 * 4 = Real.pi/2 by ring,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

theorem base_decay {a : ℝ} (ha : 0 < a) : Decay a base := by
  refine ⟨ha,fun _ => bump_smooth,(finite_iff ..).mpr ?_⟩
  intro n
  have h : HasCompactSupport (iteratedDeriv n bump) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact pulse_compact
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  let w := fun t : ℝ => exp (a*|t|)
  have hw : Continuous w := (continuous_const.mul continuous_id.abs).rexp
  have hq : HasCompactSupport (w * iteratedDeriv n bump) := h.mul_left
  obtain ⟨M,m⟩ := hq.exists_bound_of_continuous (hw.mul
    (bump_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)))
  refine ⟨M,?_⟩
  rintro _ ⟨_,x,rfl⟩
  simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,w,abs_of_pos (exp_pos _)]
    using m x

theorem base_nn (t : ℝ) : 0 ≤ base () t :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

variable {f p : Test Unit} {a : ℝ}

theorem mode_wave (f : Test Unit) (t : ℝ) :
    mode Obstruction.trivial f (Complex.I * freq) 0 0 () t = wave f t := by
  simp only [mode,Obstruction.trivial,MonoidHom.coe_mk,OneHom.coe_mk,
    Matrix.one_apply_eq,mul_one,wave,spin,Complex.ofReal_mul]
  congr 2
  ring

theorem wave_int (h : Decay a f) : Integrable (wave f) := by
  have hi := mode_integrable Obstruction.trivial h (w:=Complex.I * freq)
    (by simpa using h.positive) 0 0 ()
  rw [show mode Obstruction.trivial f (Complex.I * freq) 0 0 () = wave f from
    funext (mode_wave f)] at hi
  exact hi

theorem coeff_eq (f : Test Unit) :
    packet (node freq) f () (0 : Fin 1) (0 : Fin 1) = coeff f := by
  change (Fintype.card Unit:ℝ)⁻¹ • ∑ g : Unit,
    ∫ t, mode Obstruction.trivial f (Complex.I * freq) 0 0 g t = _
  rw [Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,inv_one,one_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall (mode_wave f))

theorem coeff_nonzero : coeff base ≠ 0 := by
  have c : Continuous (fun t => cos (freq*t) * bump t) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul bump_smooth.continuous
  have q : HasCompactSupport (fun t => cos (freq*t) * bump t) := pulse_compact.mul_left
  have nn : 0 ≤ fun t => cos (freq*t) * bump t := by
    intro t
    rcases le_or_gt 2 |t| with h|h
    · simp [bump_off h]
    have w := abs_lt.mp h
    have r := mul_lt_mul_of_pos_left w.1 Real.pi_pos
    have s := mul_lt_mul_of_pos_left w.2 Real.pi_pos
    exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
      (by unfold freq; nlinarith [Real.pi_pos]) (by unfold freq; nlinarith [Real.pi_pos])) (base_nn t)
  have pos : 0 < ∫ t, cos (freq*t) * bump t :=
    integral_pos_of_integrable_nonneg_nonzero c (c.integrable_of_hasCompactSupport q) nn
      (x:=0) (by norm_num [bump,smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)])
  have hr : (coeff base).re = ∫ t, cos (freq*t) * bump t := by
    have e := Complex.reCLM.integral_comp_comm
      (wave_int (base_decay (show (0:ℝ) < 1 from zero_lt_one)))
    refine e.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with t
    change (spin t * (bump t : ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      spin,Complex.exp_ofReal_mul_I_re]
  exact fun e => by rw [← hr,e,Complex.zero_re] at pos; exact (lt_irrefl _) pos

end Quantitative.Example
