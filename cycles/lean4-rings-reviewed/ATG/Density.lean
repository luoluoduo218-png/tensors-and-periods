import ATG.Places
import ATG.Frame

/-! Canonical measure on the active locus. Divide by |G| exactly once.
In particular an identically zero seam gives the zero measure even if the
active locus is empty. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G]

def activeSet (A : Seam S G) (a : S) := {p : ℝ × G | 0 < A.val a p.1 p.2}
def line (A : Seam S G) (a : S) (g : G) := {t : ℝ | 0 < A.val a t g}
def includeLine (A : Seam S G) (a : S) (g : G) (t : line A a g) : activeSet A a :=
  ⟨(t.1,g),t.2⟩

variable [MeasurableSpace G] (A : Seam S G)
def part (a : S) (g : G) : Measure (activeSet A a) :=
  (Measure.comap (fun t : line A a g => t.val) (axis A a g)).map (includeLine A a g)

theorem part_mass (F : Functions A) (a : S) (ha : A.cut a) (g : G) :
    part A a g Set.univ = axis A a g Set.univ := by
  have ml : MeasurableSet (line A a g) :=
    (isOpen_lt continuous_const (F.smooth a ha g).continuous).measurableSet
  have m : Measurable (includeLine A a g) :=
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  rw [part,Measure.map_apply m MeasurableSet.univ,Set.preimage_univ,
    (MeasurableEmbedding.subtype_coe ml).comap_apply,Set.image_univ,Subtype.range_coe]
  apply measure_congr
  filter_upwards [axis_active F ha g] with x hx
  exact propext ⟨fun _ => Set.mem_univ x,fun _ => hx⟩

variable [Fintype G]

def weightedMeasure (a : S) : Measure (activeSet A a) :=
  ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹) • Measure.sum (part A a)

theorem measure_univ (F : Functions A) (a : S) (ha : A.cut a) :
    weightedMeasure A a Set.univ =
      ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹) * ∑ g, axis A a g Set.univ := by
  simp only [weightedMeasure,Measure.smul_apply,Measure.sum_apply _ MeasurableSet.univ,
    part_mass A F a ha,tsum_fintype,smul_eq_mul]

/-- V1 seam normalization and compactness of cuts. -/
structure Mass : Prop where
  compact : ∀ a, A.cut a → ∃ l r, window A a l r
  mean : ∀ a, A.cut a → A.μ a = (Fintype.card G : ℝ)⁻¹ * ∑ g, (axis A a g).real Set.univ

def density (F : Functions A) (m : Mass A) (a : S) (ha : A.cut a) : Density A a := by
  have fin (g) : axis A a g Set.univ < ⊤ := by
    obtain ⟨l,r,win⟩ := m.compact a ha
    exact (axis_finite F ha win g).measure_univ_lt_top
  have f : IsFiniteMeasure (weightedMeasure A a) := by
    constructor
    rw [measure_univ A F a ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr (fun g _ => fin g))
  exact {
    X := activeSet A a
    μ := weightedMeasure A a
    finite := f
    time := fun p => p.val.1
    color := fun p => p.val.2
    active := fun p => p.property
    mass := by
      rw [measureReal_def,measure_univ A F a ha,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_sum (fun g _ => (fin g).ne),m.mean a ha]
      rfl }

variable [MeasurableSingletonClass G] {A} {c : S} {M : ℝ}

theorem atlas_integrable (F : Functions A) (m : Mass A) (T : Atlas A c M)
    (a : S) (ha : A.cut a) (win : window A a 1 M) :
    let u := density A F m a ha
    Integrable (fun x => ∑ v, T.β v * T.V v (u.time x) (u.color x)) u.μ := by
  classical
  let V (g : G) (x : ℝ) := ∑ v, T.β v * T.V v x g
  have reg (g) : ContinuousOn (V g) (Set.Icc 1 M) :=
    continuousOn_finset_sum _ fun v _ => continuousOn_const.mul (T.regular v g)
  let x (p : activeSet A a) : Set.Icc 1 M := ⟨p.val.1,win _ _ p.property⟩
  let g (p : activeSet A a) := p.val.2
  have mx : Measurable x := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have mg : Measurable g := measurable_snd.comp measurable_subtype_coe
  have meas : Measurable (fun p => V (g p) (x p)) := by
    have e : (fun p => V (g p) (x p)) =
        fun p => ∑ i : G, if g p = i then V i (x p) else 0 := by ext; simp
    rw [e]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite (mg (measurableSet_singleton i))
      ((reg i).restrict.measurable.comp mx) measurable_const
  have bound (i : G) : ∃ b, ∀ t ∈ Set.Icc 1 M, ‖V i t‖ ≤ b := by
    obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn (reg i).norm).bddAbove
    exact ⟨b,fun t ht => hb ⟨t,ht,rfl⟩⟩
  choose b hb using bound
  obtain ⟨K,_,up⟩ := widen b
  haveI : IsFiniteMeasure (weightedMeasure A a) := (density A F m a ha).finite
  exact (integrable_const (μ := weightedMeasure A a) K).mono' meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (hb (g p) _ (x p).property).trans (up _))

variable {V Ω : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : S →+ V) (D : Spectral.Family V Ω)

/-- The external two-seam equality on the genuine weighted integral. -/
def TwoSeams (T : Atlas A c M) : Prop := ∀ a, A.cut a → window A a 1 M →
  (∫ p : activeSet A a, ∑ v, T.β v * T.V v p.val.1 p.val.2 ∂weightedMeasure A a) =
    polarized A P D a c

def toExplicit (F : Functions A) (m : Mass A) (T : Atlas A c M)
    (formula : TwoSeams P D T) : Explicit P D T where
  measure := density A F m
  integrable := atlas_integrable F m T
  formula := fun a ca w => formula a ca w

end ATG.Cycle.Fine
