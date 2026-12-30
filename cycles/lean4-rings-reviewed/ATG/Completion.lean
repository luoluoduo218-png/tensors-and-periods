import ATG.Conductor

/-! Express the two outstanding analytic statements separately.
The prime-power term uses earlier time as the target of the shift,
i.e. the inverse-coset orientation in en:density. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset Filter Topology MeasureTheory
open scoped Classical
namespace ATG.Cycle.Fine
namespace Level
variable {G S : Type} [Group G] [Fintype G] [AddCommGroup S]
  (L : Level G) (A : Seam S G)

def archOnly : Places G where
  P := L.Arch
  β := L.archWeight
  chart v := Chart.infinity (L.conjugation v)
  nn := L.archNN

def primeRow (M : ℝ) (a : S) (y : ℝ × G) : ℝ :=
  ∑ v : Σ r : Primes M, L.atPrime r.val.val,
    L.primeWeight v.1.val.val v.2 *
      (Chart.prime ((L.data _ v.2).orbit v.1)).pastValue A a 1 y.1 y.2

theorem split_row (M : ℝ) (a : S) (b : G → G → ℝ) (m : ℕ) :
    (L.places M).row A b m a = L.archOnly.row A b m a + L.primeRow A M a := by
  funext y
  simp only [Places.row,places,Fintype.sum_sum_type,archOnly,primeRow,Pi.add_apply,
    Sum.elim_inl,Sum.elim_inr,add_assoc]
  rfl

variable [MeasurableSpace G] [MeasurableSingletonClass G]
def primeEnergy (M : ℝ) (a : S) :=
  ∫ y, L.primeRow A M a y ∂ambient A a

theorem split_self (F : Functions A) (M : ℝ) (a : S) (ha : A.cut a)
    (w : window A a (-M) M) (b : G → G → ℝ) (m : ℕ) :
    (L.places M).selfTerm A b m a = L.archOnly.selfTerm A b m a + L.primeEnergy A M a := by
  have i := (L.places M).integrable F ha w b m
  have j := L.archOnly.integrable F ha w b m
  have k : Integrable (L.primeRow A M a) (ambient A a) := by
    rw [L.split_row] at i
    simpa using i.sub j
  rw [Places.selfTerm,L.split_row]
  exact integral_add j k

end Level
namespace Fields
open Analytic
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  {J : Type} [Fintype J]

/-- Common delta coefficient of twice the real logarithmic derivative.
The time cutoff is m ↦ 1/(m+1); hence x starts at twice that number. -/
def delta (m : ℕ) : ℝ := -Real.log Real.pi +
  ∫ x : ℝ in Set.Ioi (2 * stepSize m), Real.exp (-x) / x

theorem delta_integrable (m : ℕ) :
    IntegrableOn (fun x => Real.exp (-x) / x) (Set.Ioi (2 * stepSize m)) := by
  have p : 0 < 2 * stepSize m := mul_pos (by norm_num) (step_pos m)
  apply ((integrableOn_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) (2*stepSize m)).div_const
    (2*stepSize m)).mono' (measurable_id.neg.exp.div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have u : 2 * stepSize m < x := hx
  simp only [id_eq]
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (p.trans u).le),neg_one_mul]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le p u.le

namespace Models
variable (U : Models K J)

def diagonal (m : ℕ) (g h : Gal K) : ℝ :=
  -((if g = h then delta m else 0) +
    (Fintype.card (Gal K):ℝ)⁻¹ * ∑ j, U.logN j *
      (Matrix.conjTranspose (U.rep j g⁻¹) * U.rep j h⁻¹).trace.re) / 2

def atFreq (u : ℝ) : Spectrum (Gal K) J where
  dim := U.dim
  rep := U.rep
  adj := U.adj
  freq _ := u

def integrand (a : Signed (Gal K)) (j : J) (u : ℝ) :=
  Spectral.hs ((U.atFreq u).fourier a j)^2 *
    (deriv (U.arch j) (crit u) / U.arch j (crit u)).re / (2*Real.pi)

def completion (a : Signed (Gal K)) := ∑ j, ∫ u, U.integrand a j u

/-- The single-profile Weil identity and the archimedean cutoff limit.
Neither refers to the two-input polarization or to any cycle. -/
structure Analysis (F : Continuation U) : Prop where
  integrable : ∀ a, Cut a → ∀ j, Integrable (U.integrand a j)
  explicit : ∀ M a, Cut a → window (seam (Gal K)) a (-M) M →
    quadratic F.spectrum a = (seam (Gal K)).μ a * (seam (Gal K)).ν a +
      U.completion a - (level K).primeEnergy (seam (Gal K)) M a
  archLimit : ∀ a, Cut a →
    Tendsto (fun m => (level K).archOnly.selfTerm (seam (Gal K)) (U.diagonal m) m a)
      atTop (𝓝 (-U.completion a))

namespace Analysis
variable {U} {F : Continuation U} (E : Analysis U F)
include E

theorem limit : WeilLimit (level K) F.spectrum U.diagonal := by
  intro M a ha w
  simp_rw [Level.split_self _ _ (functions_spec (Gal K)) M a ha w,E.explicit M a ha w]
  convert (E.archLimit a ha).add_const ((level K).primeEnergy (seam (Gal K)) M a) using 2
  ring

end Analysis
end Models
end Fields
end ATG.Cycle.Fine
