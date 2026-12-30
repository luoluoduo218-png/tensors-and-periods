import Axis.Price

/-! Real poles may change sign from one place to the next. Raise
both twists to their pointwise maximum, then use two effective pins.
No signed increase is used as a morphism of the diagram. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable {R : Complexes n (seam G) L} {D : Spectrum G Ω}
    (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)
    {X Y : Div n L M}

def roof (X Y : Div n L M) : Div n L M :=
  ⟨fun i v => max (X.unary i v) (Y.unary i v),X.rim,X.chord⟩

def gap (i : Edge n) (X Z : Div n L M) (le : ∀ v, X.unary i v ≤ Z.unary i v) :
    Pin n L M := ⟨i,fun v => Z.unary i v - X.unary i v,fun v => sub_nonneg.mpr (le v)⟩

theorem recover (i : Edge n) {X Z : Div n L M} (le : ∀ v, X.unary i v ≤ Z.unary i v)
    (rim : Z.rim = X.rim) (ch : Z.chord = X.chord)
    (away : ∀ j, j ≠ i → Z.unary j = X.unary j) :
    (gap i X Z le).lower Z = X := by
  refine twist_ext (fun j v => ?_) (fun j => ?_) (fun j => ?_)
  · by_cases e : j = i
    · simp [Pin.lower,Pin.piece,Piece.lower,Piece.pole,gap,e]
    · simp [Pin.lower,Pin.piece,Piece.lower,Piece.pole,gap,e,away j e]
  · rw [Pin.same_rim,rim]
  · rw [Pin.same_chord,ch]

include H h inert

theorem one_axis (i : Edge n) (c : Clean D X) (rim : X.rim = Y.rim)
    (ch : X.chord = Y.chord) (away : ∀ j, j ≠ i → X.unary j = Y.unary j) :
    residual R D X = residual R D Y := by
  have c' : Clean D (roof X Y) := c
  have a := subtract_pin H h inert (gap i X (roof X Y) fun v => le_max_left _ _) _ c'
  have b := subtract_pin H h inert (gap i Y (roof X Y) fun v => le_max_right _ _) _ c'
  rw [recover (X:=X) (Z:=roof X Y) i (fun _ => le_max_left _ _) rfl rfl (fun j hj => by simp [roof,away j hj])] at a
  rw [recover (X:=Y) (Z:=roof X Y) i (fun _ => le_max_right _ _) rim ch (fun j hj => by simp [roof,away j hj])] at b
  exact a.trans b.symm

theorem all_axes (c : Clean D X) (rim : X.rim = Y.rim) (ch : X.chord = Y.chord) :
    residual R D X = residual R D Y := by
  let replace (U : Finset (Edge n)) : Div n L M :=
    ⟨fun j => if j ∈ U then X.unary j else Y.unary j,X.rim,X.chord⟩
  have same (U) : residual R D (replace U) = residual R D Y := by
    induction U using Finset.induction_on with
    | empty =>
      have eq : replace ∅ = Y := by
        refine twist_ext (fun j v => by simp [replace]) (congrFun rim) (congrFun ch)
      rw [eq]
    | @insert i U _ ih =>
      refine Eq.trans (one_axis H h inert (X:=replace (insert i U)) (Y:=replace U)
        i c rfl rfl ?_) ih
      intro j hj
      simp [replace,hj]
  have eq : replace univ = X := by
    exact twist_ext (fun _ _ => by simp [replace]) (fun _ => rfl) (fun _ => rfl)
  simpa only [eq] using same univ

theorem signed_difference (i : Edge n) (c : Clean D X) (rim : X.rim = Y.rim)
    (ch : X.chord = Y.chord) (away : ∀ j, j ≠ i → X.unary j = Y.unary j) :
    atDiv R X - atDiv R Y =
      scale R * (width X i - width Y i) * value D Y (univ.erase i) := by
  have q := one_axis H h inert i c rim ch away
  have z : ∀ j, j ≠ i → width X j = width Y j := by
    intro j hj
    simp only [width,widthAt,unaryMass,away j hj,rim,ch]
  have p : value D X univ - value D Y univ =
      (width X i - width Y i) * value D Y (univ.erase i) := by
    unfold value
    rw [rim]
    exact poly_change _ _ (mem_univ _) z
  rw [mul_assoc,← p]
  unfold residual at q
  linarith


end RimEuler
