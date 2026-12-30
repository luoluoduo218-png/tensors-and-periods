import ATG.Density

/-! Extend the density on the active locus by zero to ℝ × G.
Verify additivity without identifying the different subtypes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
    {a b : S}

theorem axis_add (F : Functions A) (ha : A.cut a) (hb : A.cut b) (g : G) :
    axis A (a+b) g = axis A a g + axis A b g := by
  have eq : (fun t => ENNReal.ofReal (A.val (a+b) t g)) =
      (fun t => ENNReal.ofReal (A.val a t g)) + fun t => ENNReal.ofReal (A.val b t g) := by
    ext t
    rw [F.add,ENNReal.ofReal_add (F.nn _ ha _ _) (F.nn _ hb _ _)]
    rfl
  rw [axis,eq,withDensity_add_right _ (F.smooth _ hb _).continuous.measurable.ennreal_ofReal]
  rfl

theorem arch_add (F : Functions A) (ha : A.cut a) (hb : A.cut b) (σ g : G) :
    archMeasure A (a+b) σ g = archMeasure A a σ g + archMeasure A b σ g := by
  simp only [archMeasure,axis_add F ha hb,Measure.map_add _ _ coord_cont.measurable,
    Measure.map_add _ _ coord_cont.neg.measurable]
  abel

variable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

def ambient (A : Seam S G) (a : S) : Measure (ℝ × G) :=
  (weightedMeasure A a).map (fun p => p.val)

theorem embedded (F : Functions A) (ha : A.cut a) :
    MeasurableEmbedding (fun p : activeSet A a => p.val) := by
  classical
  apply MeasurableEmbedding.subtype_coe
  apply measurableSet_lt measurable_const
  have e : (fun p : ℝ × G => A.val a p.1 p.2) =
      fun p => ∑ g : G, if p.2 = g then A.val a p.1 g else 0 := by
    ext; simp
  rw [e]
  exact Finset.measurable_sum _ fun g _ =>
    Measurable.ite (measurable_snd (measurableSet_singleton g))
      ((F.smooth _ ha g).continuous.measurable.comp measurable_fst) measurable_const

omit [Fintype G] [MeasurableSingletonClass G] in
theorem push_line (F : Functions A) (ha : A.cut a) (g : G) :
    (part A a g).map (fun p => p.val) = (axis A a g).map (fun t => (t,g)) := by
  have ml : MeasurableSet (line A a g) :=
    (isOpen_lt continuous_const (F.smooth a ha g).continuous).measurableSet
  have m : Measurable (includeLine A a g) :=
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  rw [part,Measure.map_map measurable_subtype_coe m]
  let i (p : line A a g) := p.val
  change (Measure.comap i (axis A a g)).map ((fun t : ℝ => (t,g)) ∘ i) = _
  dsimp only [i]
  rw [← Measure.map_map (show Measurable (fun t : ℝ => (t,g)) from measurable_id.prodMk measurable_const) measurable_subtype_coe,
    (MeasurableEmbedding.subtype_coe ml).map_comap,Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (s := line A a g) (axis_active F ha g)]

omit [MeasurableSingletonClass G] in
theorem ambient_eq (F : Functions A) (ha : A.cut a) :
    ambient A a = ENNReal.ofReal ((Fintype.card G:ℝ)⁻¹) •
      Measure.sum (fun g : G => (axis A a g).map (fun t => (t,g))) := by
  simp only [ambient,weightedMeasure,Measure.map_smul,Measure.map_sum
    measurable_subtype_coe.aemeasurable,push_line F ha]

omit [MeasurableSingletonClass G] in
theorem ambient_add (F : Functions A) (ha : A.cut a) (hb : A.cut b) (hc : A.cut (a+b)) :
    ambient A (a+b) = ambient A a + ambient A b := by
  rw [ambient_eq F hc,ambient_eq F ha,ambient_eq F hb,← smul_add,Measure.sum_add_sum]
  have m (g : G) : Measurable (fun t : ℝ => (t,g)) := measurable_id.prodMk measurable_const
  simp only [axis_add F ha hb,Measure.map_add _ _ (m _)]

theorem active_ae (F : Functions A) (ha : A.cut a) :
    ∀ᵐ p ∂ambient A a, 0 < A.val a p.1 p.2 :=
  (embedded F ha).ae_map_iff.mpr <| Filter.Eventually.of_forall fun p => p.property

end ATG.Cycle.Fine
