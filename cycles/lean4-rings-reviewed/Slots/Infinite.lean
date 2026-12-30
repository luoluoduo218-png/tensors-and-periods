import Slots.FullCost

/-! At infinity choose the sign of the coordinate so the first
active point is positive. Both signs of the other seam are retained.
We verify that the infimum is genuine, including all integrability
requirements, even without a small-radius bound in the fee estimate. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory Filter ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
    {M x y ρ : ℝ} {g : G} {a c : S}

theorem arch_one_colour (L : Level G) (v : L.Arch) (ha : thin A M ρ a)
    (hx : 0 < A.val a x g) :
    archMeasure A a (L.conjugation v) g = (axis A a g).map coord := by
  have hz : (fun t => ENNReal.ofReal (A.val a t (g * L.conjugation v))) = 0 := by
    funext t
    exact ENNReal.ofReal_of_nonpos (le_of_not_gt (L.onlyPositiveSign ha v x g hx t))
  have zero : axis A a (g * L.conjugation v) = 0 := by
    unfold axis
    rw [hz,withDensity_zero]
  simp [archMeasure,zero]

theorem fee_bound (D C : Measure ℝ) (x y : ℝ) : BddBelow (fees D C x y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,_,_,_,rfl⟩
  have hn (μ : Measure ℝ) : 0 ≤ ∫ u, kernel z u ∂μ :=
    integral_nonneg (fun u => by unfold kernel; positivity)
  exact div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)

/-- For either sign of y, the point of that sign of absolute value
3/2 lies strictly in the gap. In particular no empty infimum is used. -/
theorem fee_witness (F : Functions A) (ca : A.cut a) (wa : window A a 1 M)
    (cc : A.cut c) (wc : window A c (-M) (-1)) (σ g : G)
    (hx : 0 < A.val a x g) (i : Bool) (hy : Chart.other A c σ g y i) :
    (fees ((axis A a g).map coord) (archMeasure A c σ g) (coord x)
      (if i then coord y else -coord y)).Nonempty := by
  letI := axis_finite F ca wa g
  letI := arch_finite F cc wc σ g
  let z : ℝ := if i then 3/2 else -(3/2)
  have hz : |z| = 3/2 := by cases i <;> norm_num [z]
  have hn : ∀ᵐ u ∂((axis A a g).map coord), |u| ≤ 1 := by
    apply (ae_map_iff coord_cont.measurable.aemeasurable
      (isClosed_le continuous_id.abs continuous_const).measurableSet).mpr
    exact (axis_active F ca g).mono (fun _ h => coord_small (wa _ _ h).1)
  have near : legal ((axis A a g).map coord) z := by
    apply legal_of_separation (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [hn] with u hu
    linarith only [abs_sub_abs_le_abs_sub z u,abs_sub_comm z u,hz,hu]
  have far : legal (archMeasure A c σ g) z := by
    apply legal_of_separation (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [arch_far F cc wc σ g] with u hu
    linarith only [abs_sub_abs_le_abs_sub u z,hz,hu]
  refine ⟨_,z,?_,near,far,rfl⟩
  have xl := abs_le.mp (coord_small (wa x g hx).1)
  have yl := coord_big (wc y _ hy).2
  rw [abs_of_pos (show 0 < coord y from exp_pos _)] at yl
  cases i
  · right
    simp only [z,Bool.false_eq_true,if_false]
    constructor <;> linarith
  · left
    simp only [z,if_true]
    constructor <;> linarith

end SlotBridge
