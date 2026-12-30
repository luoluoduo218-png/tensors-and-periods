import Pad.Wave

/-! A completely explicit interpolation formula for one frequency. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ATG.Cycle.Fine.Analytic
namespace Quantitative.Example
open Obstruction
variable {f p : Test Unit} {a : ℝ}

theorem coeff_packet (e : coeff p = coeff f) : SamePacket (node freq) p f := by
  unfold SamePacket
  ext z i j : 3
  cases z
  change Fin 1 at i j
  rw [Fin.eq_zero i,Fin.eq_zero j,coeff_eq,coeff_eq,e]

theorem coeff_bound (h : Decay a f) : ‖coeff f‖ ≤ factor a 0 * size a 0 f := by
  have ha : |(0:ℝ)| < a := by simpa using h.positive
  refine (norm_integral_le_integral_norm (wave f)).trans ?_
  refine (integral_mono (wave_int h).norm
    ((tail_integrable ha).const_mul (size a 0 f)) ?_).trans_eq ?_
  · intro t
    simpa only [wave,norm_mul,spin_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      envelope,zero_mul,exp_zero] using h.at_zero () t
  · rw [integral_const_mul,tail_integral ha,mul_comm]

theorem coeff_add (hf : Decay a f) (hp : Decay a p) :
    coeff (f+p) = coeff f + coeff p := by
  rw [coeff,coeff,coeff,← integral_add (wave_int hf) (wave_int hp)]
  simp only [wave,Pi.add_apply,Complex.ofReal_add,mul_add]

def single (x r : ℝ) : Test Unit := r • shift (-x) base
def pair (x r : ℝ) := single x (max r 0) + single (x+8) (max (-r) 0)
def amplitude (x : ℝ) (f : Test Unit) := coeff f / (spin x * coeff base)
def build (x : ℝ) (f : Test Unit) :=
  pair x (amplitude x f).re + pair (x+4) (amplitude x f).im

theorem single_decay (ha : 0 < a) (x r : ℝ) : Decay a (single x r) :=
  ((base_decay ha).shifted (-x)).smul r

theorem pair_decay (ha : 0 < a) (x r : ℝ) : Decay a (pair x r) :=
  (single_decay ha _ _).add (single_decay ha _ _)

theorem single_coeff (x r : ℝ) :
    coeff (single x r) = (r : ℂ) * spin x * coeff base := by
  rw [coeff,coeff,← integral_const_mul,← integral_add_left_eq_self (wave (single x r)) x]
  apply integral_congr_ae
  filter_upwards with t
  change spin (x+t) * ((r * base () (-x+(x+t)) : ℝ) : ℂ) = _
  rw [neg_add_cancel_left,spin_add,Complex.ofReal_mul,wave]
  ring

theorem turn (x : ℝ) : spin (x+8) = -spin x := by
  rw [show x+8 = x+4+4 by ring,spin_add,spin_add,spin_quarter,
    mul_assoc,Complex.I_mul_I,mul_neg_one]

theorem pair_coeff (x r : ℝ) : coeff (pair x r) = (r : ℂ) * spin x * coeff base := by
  have h := congrArg Complex.ofReal (max_zero_sub_max_neg_zero_eq_self r)
  rw [Complex.ofReal_sub] at h
  rw [pair,coeff_add (single_decay zero_lt_one _ _) (single_decay zero_lt_one _ _),
    single_coeff,single_coeff,turn]
  linear_combination (spin x * coeff base) * h

theorem built (x : ℝ) (f : Test Unit) : SamePacket (node freq) (build x f) f := by
  apply coeff_packet
  rw [build,coeff_add (pair_decay zero_lt_one _ _) (pair_decay zero_lt_one _ _),
    pair_coeff,pair_coeff,spin_add x 4,spin_quarter]
  calc
    _ = (((amplitude x f).re : ℂ) + (amplitude x f).im * Complex.I) *
        (spin x * coeff base) := by ring
    _ = coeff f := by
      rw [Complex.re_add_im,amplitude]
      exact div_mul_cancel₀ _ (mul_ne_zero (Complex.exp_ne_zero _) coeff_nonzero)

def price (a : ℝ) := factor a 0 / ‖coeff base‖

theorem amplitude_bound (h : Decay a f) (x : ℝ) :
    ‖amplitude x f‖ ≤ price a * size a 0 f := by
  rw [amplitude,norm_div,norm_mul,spin_norm,one_mul,price,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (coeff_bound h) (norm_nonneg _)

end Quantitative.Example
