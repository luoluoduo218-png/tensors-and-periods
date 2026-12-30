import ATG.Product
import ATG.Ambient
import ATG.Transform

/-! Pushforward of the actual normalized product measure for real time × G. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset
namespace ATG.Cycle.Fine.Analytic
variable {G : Type} [Group G] [Fintype G] {a b : Signed G}

theorem mass_spec (G : Type) [Group G] [Fintype G] : Mass (seam G) where
  compact a h := by
    have k : IsCompact (⋃ g, tsupport (a g).val) := isCompact_iUnion fun g => (h g).1
    obtain ⟨l,hl⟩ := k.bddBelow
    obtain ⟨r,hr⟩ := k.bddAbove
    refine ⟨l,r,?_⟩
    intro x g hx
    have mem : x ∈ ⋃ g, tsupport (a g).val := Set.mem_iUnion.mpr
      ⟨g,subset_tsupport _ (show x ∈ Function.support (a g).val from ne_of_gt hx)⟩
    exact ⟨hl mem,hr mem⟩
  mean a h := by
    change (Fintype.card G:ℝ)⁻¹ * ∑ g, moment 0 ⟨le_rfl,zero_le_one⟩ (a g) = _
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    change (∫ x, twisted 0 (a g).val x) = (axis (seam G) a g).real Set.univ
    simp only [twisted,zero_mul,exp_zero,one_mul,measureReal_def,axis,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (h g).2)
      (smooth a g).continuous.aestronglyMeasurable

theorem finite_axis (ha : Cut a) (g : G) : IsFiniteMeasure (axis (seam G) a g) := by
  obtain ⟨l,r,w⟩ := (mass_spec G).compact a ha
  exact axis_finite (functions_spec G) ha w g

theorem shift (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ z in s, f (z-x)) = ∫⁻ y in (fun y => x+y) ⁻¹' s, f y := by
  have h := setLIntegral_map (μ := volume) hs (hf.comp (measurable_id.sub_const x))
    (measurePreserving_add_left volume x).measurable
  rw [(measurePreserving_add_left volume x).map_eq] at h
  simpa [Function.comp_def] using h

theorem line_distribution (ha : Cut a) (hb : Cut b) (j k : G) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫⁻ z in s, ENNReal.ofReal (lineConv (a j).val (b k).val z)) =
    ((axis (seam G) a j).prod (axis (seam G) b k)) ((fun p => p.1+p.2) ⁻¹' s) := by
  haveI := finite_axis hb k
  have fa := (smooth a j).continuous
  have fb := (smooth b k).continuous
  have h (z : ℝ) : ENNReal.ofReal (lineConv (a j).val (b k).val z) =
      ∫⁻ x, ENNReal.ofReal ((a j).val x) * ENNReal.ofReal ((b k).val (z-x)) := by
    have hi : Integrable (fun x => (a j).val x * (b k).val (z-x)) :=
      (hb k).1.convolutionExists_right mult fa.locallyIntegrable fb z
    rw [lineConv_apply,ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => mul_nonneg ((ha j).2 x) ((hb k).2 _))]
    simp_rw [ENNReal.ofReal_mul ((ha j).2 _)]
  have m := (measurable_fst.add measurable_snd) hs
  simp_rw [h]
  rw [lintegral_lintegral_swap,Measure.prod_apply m]
  · erw [axis,lintegral_withDensity_eq_lintegral_mul _ fa.measurable.ennreal_ofReal
      (measurable_measure_prodMk_left m)]
    apply lintegral_congr
    intro x
    erw [Pi.mul_apply,lintegral_const_mul _ (fb.measurable.ennreal_ofReal.comp
      (measurable_id.sub_const x)),shift x hs fb.measurable.ennreal_ofReal,
      axis,withDensity_apply _ (measurable_prodMk_left m)]
    rfl
  · exact ((fa.measurable.ennreal_ofReal.comp measurable_snd).mul
      (fb.measurable.ennreal_ofReal.comp (measurable_fst.sub measurable_snd))).aemeasurable

theorem product_axis (ha : Cut a) (hb : Cut b) (g : G) {s : Set ℝ} (hs : MeasurableSet s) :
    axis (seam G) (convolve a b) g s =
    ENNReal.ofReal ((Fintype.card G:ℝ)⁻¹) * ∑ j,
      ((axis (seam G) a j).prod (axis (seam G) b (j⁻¹*g))) ((fun p => p.1+p.2) ⁻¹' s) := by
  let f (j : G) (x : ℝ) := ENNReal.ofReal (lineConv (a j).val (b (j⁻¹*g)).val x)
  have mf (j : G) (_ : j ∈ univ) : Measurable (f j) :=
    (line_smooth a hb j (j⁻¹*g)).continuous.measurable.ennreal_ofReal
  have e (x : ℝ) : ENNReal.ofReal ((seam G).val (convolve a b) x g) =
      ENNReal.ofReal ((Fintype.card G:ℝ)⁻¹) * ∑ j, f j x := by
    change ENNReal.ofReal ((convolve a b g).val x) = _
    rw [conv_eq ha hb,product,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => line_positive ha hb _ _ _)]
  rw [axis,withDensity_apply _ hs]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finset_sum _ mf]
  simp_rw [f,line_distribution ha hb _ _ hs]

theorem scaled_prod {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [SFinite ν] (c : ENNReal) (hc : c ≠ ⊤) :
    (c • μ).prod (c • ν) = c • c • μ.prod ν := by
  ext s hs
  rw [Measure.prod_apply hs,Measure.smul_apply,Measure.smul_apply,Measure.prod_apply hs,
    lintegral_smul_measure]
  simp only [Measure.smul_apply,smul_eq_mul,lintegral_const_mul' _ _ hc]

variable [MeasurableSpace G] [MeasurableSingletonClass G]

def operation (p : (ℝ × G) × (ℝ × G)) : ℝ × G :=
  (p.1.1 + p.2.1,p.1.2 * p.2.2)

theorem operation_meas : Measurable (operation (G:=G)) := by
  have m : Measurable (fun p : G × G => p.1 * p.2) := measurable_of_countable _
  exact (measurable_fst.fst.add measurable_snd.fst).prodMk
    (m.comp (measurable_fst.snd.prodMk measurable_snd.snd))

def insertTime (g : G) (t : ℝ) := (t,g)
omit [Fintype G] [Group G] [MeasurableSingletonClass G] in
theorem insert_meas (g : G) : Measurable (insertTime g) := measurable_id.prodMk measurable_const

theorem prod_eval (ha : Cut a) (hb : Cut b) (g h : G) {E : Set (ℝ × G)} (m : MeasurableSet E) :
    (((axis (seam G) a g).map (insertTime g)).prod
      ((axis (seam G) b h).map (insertTime h))) (operation ⁻¹' E) =
    ((axis (seam G) a g).prod (axis (seam G) b h))
      ((fun p => p.1+p.2) ⁻¹' ((insertTime (g*h)) ⁻¹' E)) := by
  haveI := finite_axis ha g
  haveI := finite_axis hb h
  rw [Measure.map_prod_map _ _ (insert_meas g) (insert_meas h),
    Measure.map_apply ((insert_meas g).prodMap (insert_meas h)) (operation_meas m)]
  rfl

theorem ambient_mul (ha : Cut a) (hb : Cut b) :
    ambient (seam G) (convolve a b) =
      ((ambient (seam G) a).prod (ambient (seam G) b)).map operation := by
  haveI (i : G) : IsFiniteMeasure (axis (seam G) b i) := finite_axis hb _
  have m (g : G) := insert_meas g
  haveI (i : G) : IsFiniteMeasure ((axis (seam G) b i).map (fun t => (t,i))) :=
    Measure.isFiniteMeasure_map _ _
  rw [ambient_eq (functions_spec G) (product_cut ha hb),ambient_eq (functions_spec G) ha,
    ambient_eq (functions_spec G) hb,scaled_prod _ _ _ ENNReal.ofReal_ne_top,Measure.prod_sum]
  ext E he
  rw [Measure.map_apply operation_meas he]
  simp only [Measure.smul_apply,Measure.sum_apply _ he,
    Measure.sum_apply _ (operation_meas he),smul_eq_mul,tsum_fintype,Fintype.sum_prod_type]
  let H (g h : G) := ((axis (seam G) a g).prod (axis (seam G) b h))
      ((fun p => p.1+p.2) ⁻¹' ((insertTime (g*h)) ⁻¹' E))
  have e (u : G) : (axis (seam G) (convolve a b) u).map (fun t => (t,u)) E =
      ENNReal.ofReal ((Fintype.card G:ℝ)⁻¹) * ∑ j, H j (j⁻¹*u) := by
    erw [Measure.map_apply (m u) he,product_axis ha hb _ ((m u) he)]
    simp only [H,mul_inv_cancel_left]
  have p (g h : G) : (((axis (seam G) a g).map (fun t => (t,g))).prod
      ((axis (seam G) b h).map (fun t => (t,h)))) (operation ⁻¹' E) = H g h :=
    prod_eval ha hb g h he
  have r (g : G) : ∑ u, H g (g⁻¹*u) = ∑ h, H g h :=
    Equiv.sum_comp (Equiv.mulLeft g⁻¹) (H g)
  simp only [e,p,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [r]

theorem haar (G : Type) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] : HaarProduct (seam G) := by
  intro a b ha hb
  haveI : IsFiniteMeasure (weightedMeasure (seam G) a) :=
    (density _ (functions_spec G) (mass_spec G) a ha).finite
  haveI : IsFiniteMeasure (weightedMeasure (seam G) b) :=
    (density _ (functions_spec G) (mass_spec G) b hb).finite
  refine (ambient_mul ha hb).trans ?_
  rw [ambient,ambient,Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map operation_meas (measurable_subtype_coe.prodMap measurable_subtype_coe)]
  rfl

end ATG.Cycle.Fine.Analytic
