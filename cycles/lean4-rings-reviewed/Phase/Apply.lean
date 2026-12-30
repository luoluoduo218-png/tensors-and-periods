import Phase.Roots
import Axis.CellCycle

/-! Apply §7.2 to the same complexes as the ring theorem, using (13)
only as a downstream bound. The input Euler identity is needed at just a
single twist. The unary difference rule transports it to the whole pencil. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open RimEuler RimEuler.Cells NumberField
namespace RingPaper.Phase

variable {n : ℕ}

section Line
variable {G : Type} [Group G] [Fintype G] {L : Level G} (X : Divisor n L)
    (v : Edge n → ℝ)

def poleLine (t : ℝ) : Divisor n L :=
  ⟨fun i => X.pole i + (t * v i) • arch L, X.profile⟩

theorem poleLine_zero : poleLine X v 0 = X := by
  refine Divisor.ext (funext fun i => ?_) rfl
  simp [poleLine]

theorem poleLine_profile (t : ℝ) : (poleLine X v t).profile = X.profile := rfl

theorem poleLine_width [MeasurableSpace G] (h : ∑ a, L.archWeight a = 1) (t : ℝ) :
    widthsOf (poleLine X v t) = fun i => widthsOf X i + t * v i := by
  funext i
  simp only [poleLine,widthsOf,mass_add,mass_smul,arch_mass h,mul_one]
  ring

end Line

attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {W : Diagram n (level K)} (X : Divisor n (level K)) (d : EffectiveLaw W F.spectrum)
    (u : circle X F.spectrum) (form : Formula W X F)
    (hT : |traceSum F.spectrum (rim X)| ≤ 2 * Real.sqrt (∏ i, RimEuler.energy F.spectrum (rim X) i))

theorem costs_nonnegative {Ω : Type} (D : Spectrum (Gal K) Ω) (i : Edge n) :
    0 ≤ RimEuler.energy D (rim X) i :=
  div_nonneg (tsum_nonneg (fun _ => sq_nonneg _)) (by norm_num)

include form in
theorem input_value :
    chi W X = lambda W * (Cells.poly X F.spectrum univ - traceSum F.spectrum (rim X)) := by
  have q := (sums W X).unique form.2
  simpa only [traceTerm,Paper.transform_eq,traceSum] using q

include u form in
theorem at_input :
    chi W X = lambda W * (m (widthsOf X) (RimEuler.energy F.spectrum (rim X)) -
        traceSum F.spectrum (rim X)) := by
  have q := input_value X form
  rw [poly_identity (arch_total (K:=K)) X u] at q
  exact q

include u form hT in
theorem euler_det :
    (chi W X : ℂ) = (lambda W : ℂ) *
      (mat (widthsOf X) (RimEuler.energy F.spectrum (rim X))
        (angle (RimEuler.energy F.spectrum (rim X)) (traceSum F.spectrum (rim X)))).det := by
  rw [at_input X u form,det_angle _ _ (costs_nonnegative X F.spectrum) hT,Complex.ofReal_mul]

include d u form

theorem fixed_profiles (Y : Divisor n (level K)) (eq : X.profile = Y.profile) :
    chi W Y = lambda W * (m (widthsOf Y) (RimEuler.energy F.spectrum (rim X)) -
        traceSum F.spectrum (rim X)) := by
  have cy : circle Y F.spectrum := by unfold circle at *; rwa [← eq]
  have a := ignore_poles d X u Y eq
  have e : rim Y = rim X := by unfold rim; rw [eq]
  rw [Cells.remainder,Cells.remainder,input_value X form,poly_identity (arch_total (K:=K)) Y cy,e] at a
  change chi W Y = lambda W * (Quantitative.intrinsic F.spectrum (widthsOf Y) (rim X) -
        traceSum F.spectrum (rim X))
  linarith

include hT

theorem euler_roots_general (Y : ℝ → Divisor n (level K))
    (eq : ∀ t, X.profile = (Y t).profile)
    (v : Edge n → ℝ) (hv : ∀ i, 0 < v i) (hs : 0 < lambda W)
    (width : ∀ t, widthsOf (Y t) = fun i => widthsOf X i + t * v i) :
    ∃ p : Polynomial ℝ, p.natDegree = n+3 ∧
      (∀ t : ℝ, HasSum (termAt W (Y t)) (p.eval t)) ∧
      (∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) := by
  obtain ⟨p,r,a,b⟩ := real_roots _ _ (widthsOf X) v _ (costs_nonnegative X F.spectrum) hT hv hs
  refine ⟨p,r,fun t => ?_,b⟩
  rw [a,← width,← fixed_profiles X d u form (Y t) (eq t)]
  exact sums W (Y t)

theorem euler_roots (v : Edge n → ℝ) (hv : ∀ i, 0 < v i) (hs : 0 < lambda W) :
    ∃ p : Polynomial ℝ, p.natDegree = n+3 ∧
      (∀ t : ℝ, HasSum (termAt W (poleLine X v t)) (p.eval t)) ∧
      (∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :=
  euler_roots_general X d u form hT (poleLine X v) (fun _ => rfl) v hv hs
    (poleLine_width X v (arch_total (K:=K)))

end RingPaper.Phase
