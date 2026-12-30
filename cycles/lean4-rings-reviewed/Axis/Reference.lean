import Axis.FullSource

/-! Read the normalization on one common unit rectangle, including
when λ=0. Constancy across exterior profiles is derived here. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω} (b : Outside n G)

variable (hb : Silent D b) (h : ∑ v, L.archWeight v = 1)
    (w : WideRule S D)

include hb in
theorem rectangle_forest :
    Graph.forest (gamma D (put b (rectangle n L 0)) b) := by
  rw [actual_graph b hb,Paper.gamma_eq D _ (clean_zero _ rfl),Graph.as_pairs]
  refine forest_of_miss (i:=0) ?_
  simp [live,rectangle,realize]

include hb h in
theorem one : matching D (put b (rectangle n L 0)) b univ = 1 := by
  rw [actual_matching b hb h,Paper.match_eq _ _ (clean_zero _ rfl),rectangle_value D h]

include hb h w in
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem measure_unit :
    atAll S (put b (rectangle n L 0)) b = Paper.unitLength (pull S b).diagram := by
  rw [← reference]
  exact rectangle_length _ D h (inertia S b hb h w)

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem silent_zero (D : Spectrum G Ω) : Silent D (0 : Outside n G) :=
  fun _ => map_zero _

include h w in
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem baseline :
    atAll S (rectangle n L 0) 0 = normalization S := by
  have z : Inertia (restrict S 0).diagram D := by
    rintro m X ⟨u,v,r,t,g⟩ j hj
    refine w X 0 u v 0 r t (fun e => free (silent_zero D e)) (fun i => ?_) j hj
    rw [full,no_fee,add_zero,add_zero]
    exact g i
  exact rectangle_length _ D h z

include hb h w
theorem common (s : Sources S D) : Paper.unitLength (pull S b).diagram = normalization S := by
  let B := rectangle n L 0
  rw [← measure_unit b hb h w]
  rcases s with a|⟨f,_⟩
  · obtain ⟨r,t⟩ := a none B 0
    have eval (c : Outside n G) (hc : Silent D c) : atAll S (put c B) c = r := by
      have g := rectangle_forest c hc (L:=L)
      obtain ⟨u,v⟩ := t (put c B) c (by simp [same,active])
        (by simpa [active,Graph.subgraph] using g)
      rw [active,one c hc h,mul_one] at v
      exact (none_value (restrict S c).diagram u).symm.trans v
    have z := eval 0 (silent_zero D)
    rw [put_zero,show atAll S B 0 = normalization S from baseline h w] at z
    exact (eval b hb).trans z.symm
  · rw [f _ _ (rectangle_forest b hb),one b hb h,mul_one]

theorem restricted (s : Sources S D) : Paper.Sources (pull S b).diagram D := by
  have p := common b hb h w s
  rcases s with a|⟨f,d⟩
  · exact Or.inl (active_chart b hb h a)
  · exact Or.inr ⟨forest b hb h p f,deletion b hb h p d⟩

theorem data (s : Sources S D) :
    Quantitative.EulerData (pull S b).diagram D (normalization S) := by
  rw [← common b hb h w s]
  exact Paper.obtain_data (restricted b hb h w s) h (inertia S b hb h w)


end AllPairs
end RimEuler
