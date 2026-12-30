import ATG.Weil

/-! Absolute integrability before the cutoff is removed. In particular
a nonintegrable Bochner integral cannot silently kill a cross term. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
  {a : S} {l r ε : ℝ}

def clipped (ε x u : ℝ) := (past x ε).indicator (kernel (coord x)) u

theorem clipped_meas (ε : ℝ) : Measurable (Function.uncurry (clipped ε)) := by
  have m : MeasurableSet {p : ℝ × ℝ | exp (ε-p.1) ≤ |p.2|} :=
    measurableSet_le (measurable_const.sub measurable_fst).exp continuous_snd.abs.measurable
  exact (measurable_const.div (continuous_snd.sub
    (coord_cont.comp continuous_fst)).abs.measurable).indicator m

theorem clipped_bound (he : 0 < ε) {x : ℝ} (hx : x ≤ r) (u : ℝ) :
    ‖clipped ε x u‖ ≤ 1 / ((exp ε-1)*exp (-r)) := by
  have p := sub_pos.mpr (one_lt_exp_iff.mpr he)
  have e : 0 < (exp ε-1)*exp (-r) := mul_pos p (exp_pos _)
  unfold clipped
  by_cases hu : u ∈ past x ε
  · rw [Set.indicator_of_mem hu,kernel,norm_div,norm_one,Real.norm_eq_abs,abs_abs]
    refine one_div_le_one_div_of_le e ?_
    have t := abs_sub_abs_le_abs_sub u (coord x)
    rw [abs_of_pos (show 0 < coord x from exp_pos _)] at t
    have d : exp (ε-x) ≤ |u| := hu
    rw [sub_eq_add_neg,exp_add] at d
    unfold coord at *
    have k := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx)) p.le
    linarith
  · rw [Set.indicator_of_not_mem hu,norm_zero]
    exact (one_div_pos.mpr e).le

theorem continuous_axis (F : Functions A) (ha : A.cut a) (w : window A a l r) (g : G)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (axis A a g) := by
  haveI := axis_finite F ha w g
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=l) (b:=r)).image hf.norm).bddAbove
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  filter_upwards [axis_active F ha g] with x hx
  exact hB ⟨x,w _ _ hx,rfl⟩

theorem past_axis (F : Functions A) (ha : A.cut a) (w : window A a l r) (g : G)
    (he : 0 < ε) (v : Chart G) :
    Integrable (fun x => v.pastValue A a ε x g) (axis A a g) := by
  cases v with
  | prime O =>
    apply continuous_axis F ha w
    apply continuous_finset_sum
    intro j _
    by_cases h : O.shift j < 0
    · simp only [if_pos h]
      exact ((F.smooth _ ha _).continuous.comp (continuous_id.add continuous_const)).mul
        (continuous_const.mul (continuous_id.rexp.min (continuous_id.add continuous_const).rexp))
    · simp only [if_neg h]
      exact continuous_const
  | infinity σ =>
    haveI := axis_finite F ha w g
    haveI := Chart.arch_bounded F ha w σ g
    let C := archMeasure A a σ g
    have e (x : ℝ) : (Chart.infinity σ).pastValue A a ε x g =
        (∫ u, clipped ε x u ∂C) / 2 := by
      rw [show clipped ε x = (past x ε).indicator (kernel (coord x)) by rfl,
        integral_indicator (show MeasurableSet (past x ε) from
          (isClosed_le continuous_const continuous_id.abs).measurableSet)]
      rfl
    simp_rw [e]
    apply Integrable.div_const
    refine (integrable_const (1 / ((exp ε-1)*exp (-r)) * C.real Set.univ)).mono'
      (clipped_meas ε).stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [axis_active F ha g] with x hx
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
      (clipped_bound he (w _ _ hx).2))

theorem Places.integrable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : Places G) (F : Functions A) (ha : A.cut a) (w : window A a l r)
    (b : G → G → ℝ) (n : ℕ) :
    Integrable (p.row A b n a) (ambient A a) := by
  rw [ambient_eq F ha,Measure.sum_fintype]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply integrable_finset_sum_measure.mpr
  intro g _
  apply (measurableEmbedding_prod_mk_right g).integrable_map_iff.mpr
  apply Integrable.add
  · apply continuous_axis F ha w
    exact continuous_id.rexp.mul (continuous_finset_sum _ fun j _ =>
      (continuous_const (y:=b g j)).mul (F.smooth a ha j).continuous)
  · exact integrable_finset_sum _ (fun v _ => (past_axis F ha w g (step_pos n)
      (p.chart v)).const_mul (p.β v))

end ATG.Cycle.Fine
