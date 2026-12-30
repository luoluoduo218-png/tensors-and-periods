import Axis.Delta

/-! A direct route via int:matching and sec:deletions-cycles. The
body of this proof does not use the active-diagram result, slot
finiteness, an inertia axiom, or the proof through cones. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {R : Complexes n (seam G) L} {D : Spectrum G Ω}

def errorTerm (R : Complexes n (seam G) L) (D : Spectrum G Ω) (X : Div n L M) :=
  atDiv R X - unitLength R * matching D X univ

def Breaks (D : Spectrum G Ω) (X : Div n L M) :=
  ∀ i, Graph.forest (Graph.subgraph (gamma D X) (univ.erase i))

theorem breaks_at {X : Div n L M} (c : Clean D X) : Breaks D X :=
  fun i => (forest_iff D X c _).mpr (deleted_forest _ _ i)

theorem independent (H : DeletionRR R D) {X Y : Div n L M}
    (g : Breaks D X) (u : X.rim = Y.rim) (t : X.chord = Y.chord) :
    errorTerm R D Y = errorTerm R D X := by
  let partialTwist (U : Finset (Edge n)) : Div n L M :=
    ⟨fun j => if j ∈ U then Y.unary j else X.unary j,X.rim,X.chord⟩
  have invariant (U : Finset (Edge n)) :
      errorTerm R D (partialTwist U) = errorTerm R D X := by
    induction U using Finset.induction_on with
    | empty =>
      have eq : partialTwist ∅ = X :=
        twist_ext (fun _ _ => by simp [partialTwist]) (fun _ => rfl) (fun _ => rfl)
      rw [eq]
    | @insert i U hi ih =>
      let P := fun v => Y.unary i v - X.unary i v
      have e : partialTwist (insert i U) = plus (partialTwist U) i P := by
        refine twist_ext (fun j v => ?_) (fun _ => rfl) (fun _ => rfl)
        by_cases h : j = i
        · simp [partialTwist,plus,P,h,hi]
        · simp [partialTwist,plus,h]
      rw [e,← ih]
      have a := signed D (partialTwist U) i P H (g i)
      rw [mul_assoc,← match_delta] at a
      unfold errorTerm
      linarith
  have full : partialTwist univ = Y :=
    twist_ext (fun _ _ => by simp [partialTwist]) (congrFun u) (congrFun t)
  rw [← full]
  exact invariant univ

theorem canonical (w : Edge n → ℝ) (x : Edge n → Signed G)
    (h : ∑ v, L.archWeight v = 1) :
    errorTerm R D (realize L M w x 0) =
      χ R w x - unitLength R * Quantitative.intrinsic D w x := by
  rw [errorTerm,to_normal,match_eq D _ (clean_zero _ rfl),value_all,realizes h]
  rfl

theorem by_deletion (H : DeletionRR R D) (h : ∑ v, L.archWeight v = 1)
    (X : Div n L M) (hc : X.chord = 0) :
    R.euler (L.atBand M X) = χ R (fullWidth L M X) X.rim := by
  have q := independent H (breaks_at (clean_zero D hc)) (Y:=realize L M (width X) X.rim 0)
    rfl hc
  rw [canonical _ _ h,errorTerm,match_eq _ _ (clean_zero D hc),value_all,width_full hc] at q
  exact (sub_left_inj.mp q).symm

theorem by_change (H : DeletionRR R D) (h : ∑ v, L.archWeight v = 1)
    (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n) (t : ℝ) :
    χ R (Function.update w i t) x - χ R w x =
      unitLength R * Quantitative.intrinsic D (Function.update w i t) x -
      unitLength R * Quantitative.intrinsic D w x := by
  have q := independent H (X:=realize L 0 w x 0)
    (Y:=realize L 0 (Function.update w i t) x 0)
    (breaks_at (clean_zero D rfl)) rfl rfl
  rw [canonical _ _ h,canonical _ _ h] at q
  linarith

theorem by_missing (B : ForestRR R D) (h : ∑ v, L.archWeight v = 1)
    (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n) (z : D.fourier (x i) = 0) :
    χ R w x = unitLength R * Quantitative.intrinsic D w x := by
  let X := realize L 0 w x 0
  have c : Clean D X := clean_zero D rfl
  have g : Graph.forest (gamma D X) := by
    rw [gamma_eq D X c,Graph.as_pairs]
    exact forest_of_miss (i:=i) fun he => (live D X.rim _).mp he z
  have eq := B X g
  rw [match_eq D X c,value_all] at eq
  unfold X at eq
  rw [to_normal,realizes h] at eq
  exact eq

/-- Only the two explicitly printed results and ∑ archWeight=1. -/
theorem from_print (B : ForestRR R D) (H : DeletionRR R D) (h : ∑ v, L.archWeight v = 1) :
    Quantitative.EulerData R D (unitLength R) where
  widths _ X := by_deletion H h X
  unary := by_change H h
  forest := by_missing B h


end Paper
end RimEuler
