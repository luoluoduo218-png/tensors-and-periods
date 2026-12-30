import Pad.Harmonic

/-! The actual dt dg integrals for both normalizations. -/
set_option autoImplicit false
noncomputable section
open Real Finset MeasureTheory ATG ATG.Cycle.Fine.Analytic
namespace Quantitative

def dg (G : Type) [Fintype G] [MeasurableSpace G] : Measure G :=
  ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ • Measure.count

section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

instance dg_probability [Nonempty G] : IsProbabilityMeasure (dg G) where
  measure_univ := by
    rw [dg,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ (Set.finite_univ),
      Set.Finite.toFinset_univ,Finset.card_univ,ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem dg_singleton (g : G) : dg G {g} = ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ := by
  rw [dg,Measure.smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]

variable [Nonempty G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem dt_dg {F : ℝ × G → V} (hc : ∀ g, Continuous (fun t => F (t,g)))
    (hi : ∀ g, Integrable (fun t => F (t,g))) :
    Integrable F (volume.prod (dg G)) ∧
    (∫ p, F p ∂volume.prod (dg G)) =
      (Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t, F (t,g) := by
  have h : Integrable F (volume.prod (dg G)) := by
    have hm : Measurable F := measurable_from_prod_countable fun g => (hc g).measurable
    exact (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hi,Integrable.of_finite⟩
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h,dg,integral_smul_measure,integral_count,
    ENNReal.toReal_ofReal (by positivity)]
end

variable {G : Type} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : ℕ} {a : ℝ} {f : Test G}

theorem transform_prod (ρ : G →* Spectral.Mat m) (h : Decay a f) {w : ℂ}
    (hw : |w.re| < a) (i j : Fin m) :
    Integrable (fun p : ℝ × G => mode ρ f w i j p.2 p.1) (volume.prod (dg G)) ∧
    (∫ p : ℝ × G, mode ρ f w i j p.2 p.1 ∂volume.prod (dg G)) =
      transform ρ f w i j :=
  dt_dg (mode_continuous ρ h w i j) (mode_integrable ρ h hw i j)

theorem packet_prod {Ω : Type} (D : Spectrum G Ω) (h : Decay a f) (z : Ω)
    (i j : Fin (D.dim z)) :
    (∫ p : ℝ × G, Complex.exp (Complex.I * D.freq z * p.1) * (f p.2 p.1 : ℂ) *
        (D.rep z) p.2⁻¹ i j ∂volume.prod (dg G)) = packet D f z i j :=
  (transform_prod (D.rep z) h (w:=Complex.I * D.freq z)
    (by simpa using h.positive) i j).2

theorem average_prod (x : Signed G) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∫ p : ℝ × G, exp (s*p.1) * (x p.2).val p.1 ∂volume.prod (dg G)) = average G s hs x :=
  (dt_dg (F := fun p : ℝ × G => exp (s*p.1) * (x p.2).val p.1)
    (fun g => (continuous_const.mul continuous_id).rexp.mul (smooth x g).continuous)
    (fun g => Line.integral (x g) hs)).2

end Quantitative
