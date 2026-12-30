import ATG.Haar

/-! Vol. I, Fourier packet on the critical line. Occurrences of a zero
may repeat. The entries on signed seams are genuine complex integrals. -/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Real
namespace ATG.Cycle.Fine.Analytic

structure Spectrum (G Ω : Type) [Group G] where
  dim : Ω → ℕ
  freq : Ω → ℝ
  rep : ∀ z, G →* Spectral.Mat (dim z)
  adj : ∀ z g, rep z g⁻¹ = Matrix.conjTranspose (rep z g)

variable {G Ω : Type} [Group G] (D : Spectrum G Ω)
namespace Spectrum

def point (z : Ω) : ℂ := ⟨1/2,D.freq z⟩

def signal (z : Ω) (i j : Fin (D.dim z)) (a : Signed G) (g : G) (t : ℝ) : ℂ :=
  (a g).val t • wave (D.point z) (D.rep z) (t,g) i j

theorem signal_integrable (z : Ω) (i j : Fin (D.dim z)) (a : Signed G) (g : G) :
    Integrable (D.signal z i j a g) := by
  let u := D.rep z g⁻¹ i j
  have hi := (Line.integral (a g) (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)).norm
  apply (hi.mul_const ‖u‖).mono'
  · exact ((smooth a g).continuous.smul
      ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
        (continuous_const (y:=u)))).aestronglyMeasurable
  filter_upwards with t
  change ‖(a g).val t • (Complex.exp (D.point z * t) * u)‖ ≤ ‖twisted _ _ t‖ * ‖u‖
  rw [norm_smul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,twisted,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact le_of_eq (by unfold point; dsimp; ring)

variable [Fintype G]
abbrev Array := ∀ z, Spectral.Mat (D.dim z)

def fourier : Signed G →ₗ[ℝ] D.Array where
  toFun a z i j := (Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t, D.signal z i j a g t
  map_add' a b := by
    ext z i j : 3
    have e (g : G) (t : ℝ) : D.signal z i j (a+b) g t =
        D.signal z i j a g t + D.signal z i j b g t := add_smul _ _ _
    simp only [Pi.add_apply,Matrix.add_apply,e,integral_add (D.signal_integrable z i j a _)
      (D.signal_integrable z i j b _),Finset.sum_add_distrib,smul_add]
  map_smul' c a := by
    ext z i j : 3
    have e (g : G) (t : ℝ) : D.signal z i j (c • a) g t = c • D.signal z i j a g t :=
      mul_smul _ _ _
    simp only [RingHom.id_apply,Pi.smul_apply,Matrix.smul_apply,e,integral_smul,
      ← Finset.smul_sum]
    exact smul_comm _ _ _

theorem matrix (a : Signed G) (z : Ω) (i j : Fin (D.dim z)) :
    D.fourier a z i j = (Fintype.card G:ℝ)⁻¹ • ∑ g, ∫ t, D.signal z i j a g t := rfl

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem on_cut (a : Signed G) (ha : Cut a) (z : Ω) (i j : Fin (D.dim z)) :
    D.fourier a z i j = ∫ p : activeSet (seam G) a,
      wave (D.point z) (D.rep z) p.val i j ∂weightedMeasure (seam G) a := by
  let f (y : ℝ × G) := wave (D.point z) (D.rep z) y i j
  have hi (g : G) (_ : g ∈ univ) :
      Integrable f ((axis (seam G) a g).map (fun t => (t,g))) := by
    apply (measurableEmbedding_prod_mk_right g).integrable_map_iff.mpr
    obtain ⟨l,r,w⟩ := (mass_spec G).compact a ha
    haveI := finite_axis ha g
    have c : Continuous fun x : ℝ => f (x,g) :=
      (continuous_const.mul Complex.continuous_ofReal).cexp.mul
        (continuous_const (y:= D.rep z g⁻¹ i j))
    obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=l) (b:=r)).image c.norm).bddAbove
    apply (integrable_const B).mono' c.aestronglyMeasurable
    filter_upwards [axis_active (functions_spec G) ha g] with x hx
    exact hB ⟨x,w _ _ hx,rfl⟩
  have eq : (∫ y, f y ∂ambient (seam G) a) =
      ∫ p : activeSet (seam G) a, f p.val ∂weightedMeasure (seam G) a :=
    (embedded (functions_spec G) ha).integral_map _
  refine Eq.trans ?_ eq
  rw [matrix,ambient_eq (functions_spec G) ha,Measure.sum_fintype,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),integral_finset_sum_measure hi]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [(measurableEmbedding_prod_mk_right g).integral_map,axis]
  erw [integral_withDensity_eq_integral_toReal_smul
    (smooth a g).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal ((ha g).2 _)]
  rfl

end Spectrum
end ATG.Cycle.Fine.Analytic
