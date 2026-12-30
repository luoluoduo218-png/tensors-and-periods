import ATG.Rim

/-! At each fixed band a single section functor on the divisor poset
serves every base point, width, refinement, pin and guard. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine
variable {S G V I : Type} [AddCommGroup S] [Group G] [NormedAddCommGroup V] [Fintype I]
    {n : ℕ} {A : Seam S G} {P : S →+ V} {H : Arithmetic (Edge n) P}
    {M : ℝ} {c : S} {T : Atlas A c M}

structure Geometry (A : Seam S G) (H : Arithmetic (Edge n) P) (β : I → ℝ) where
  C : Type
  [cat : Category.{0} C]
  [abelian : Abelian C]
  len : Length C
  W : SectionFunctor n A I C
  need : (Edge n → S) → (Fin n → S) → Edge n → ℝ
  wide : ∀ D : Twist n S I, D.chord = 0 → (∀ i, need D.rim D.chord i ≤ unaryMass β D i) →
    len.val (W.obj D) =
      H.chi (widths (unaryMass β D) (src A) (incoming A) D.rim) D.rim

attribute [instance] Geometry.cat Geometry.abelian

structure Family (n : ℕ) (T : Atlas A c M) where
  x : Edge n → S
  d : Edge n → S
  h : ℕ → S
  close_eq : d (close n) = c
  ca : ∀ i, A.cut (d i)
  cc : A.cut c
  wc : window A c (-M) (-1)
  first : h 0 = atEdge d 0
  guards : ∀ i ≤ n+1, A.cut (h i)
  tiny : ∃ ρ, 0 < ρ ∧ ρ < T.radius ∧ thin A M ρ (h (n+1))
  pay : T.admissible (h (n+1))

namespace Family
variable (Y : Family n T) (u : T.Place → ℝ) (b : Edge n → ℝ)

def atSet := twist u (T.duration (Y.h (n+1))) b Y.x Y.d Y.h

theorem monotone (F : Functions A) {U V : Finset (Tag n)} (h : U ⊆ V) :
    Below A (Y.atSet u b V) (Y.atSet u b U) :=
  twist_mono F u _ b Y.x Y.d Y.h (fun v => (T.pays Y.pay v).1) Y.ca Y.guards h

variable (D : Geometry A H T.β)

def cube (F : Functions A) : WideCube (Tag n) D.C :=
  D.W.cube (Y.atSet u b) (fun h => Y.monotone u b F h)

def isWide := ∀ U i, D.need (Y.atSet u b U).rim (Y.atSet u b U).chord i ≤
  unaryMass T.β (Y.atSet u b U) i

theorem eventuallyWide (unit : ∑ v, T.β v * u v = 1) :
    ∃ r : ℝ, ∀ t, r ≤ t → Y.isWide u (lifted b t) D := by
  let req (p : Finset (Tag n) × Edge n) :=
    D.need (Y.atSet u b p.1).rim (Y.atSet u b p.1).chord p.2 -
      unaryMass T.β (Y.atSet u b p.1) p.2
  obtain ⟨r,_,hr⟩ := widen req
  refine ⟨r,?_⟩
  intro t ht U i
  have h : D.need (Y.atSet u b U).rim (Y.atSet u b U).chord i -
      unaryMass T.β (Y.atSet u b U) i ≤ t := (hr (U,i)).trans ht
  rw [atSet,unary_eq _ _ _ _ _ _ _ unit] at h
  change D.need (Y.atSet u b U).rim (Y.atSet u b U).chord i ≤ _
  rw [atSet,atSet,unary_eq _ _ _ _ _ _ _ unit,lifted]
  linarith

variable (F : Functions A)

/-- Exact geometric uses of the forest bound and Rules 3 and 4 on
the canonical H⁰ quotient maps. -/
structure Rules : Prop where
  path : ∀ i < n+2, ∀ U, Mono ((Y.cube u b D F).rise U (edges (edgeTag n) i) (edgeTag n i))
  pin : Mono ((Y.cube u b D F).rise ∅ (edges (edgeTag n) (n+2)) (lastTag n true))
  join : ∀ i < n+1, commonUnits A (Y.h i) (atEdge Y.d (i+1)) (Y.h (i+1)) →
    (Y.cube u b D F).rise ∅ {guardTag n i,edgeTag n (i+1)} (guardTag n (i+1)) = 0
  closePair : (∀ v, 0 ≤ T.duration (Y.h (n+1)) v ∧
      ∀ t ∈ T.tests (Y.h (n+1)) v, t ≤ T.duration (Y.h (n+1)) v) →
    (Y.cube u b D F).rise ∅ {guardTag n (n+1),lastTag n false} (lastTag n true) = 0

theorem upperCorners (unit : ∑ v, T.β v * u v = 1) (wide : Y.isWide u b D) (top : Bool)
    (z : Fin (n+2) → Bool) :
    D.len.val ((Y.cube u b D F).W (rimCuts false top z)) =
      face (fun w => actual A H b (vertex Y.x Y.d w)) top z := by
  change D.len.val (D.W.obj (Y.atSet u b (rimCuts false top z))) = _
  rw [atSet,D.wide _ (rim_chord _ _ _ _ _ _ _ _ _) (wide _),width_close _ _ _ _ _ _ _ unit,
    rim_close]
  rfl

theorem pinCorners (unit : ∑ v, T.β v * u v = 1) (wide : Y.isWide u b D)
    (z : Fin (n+2) → Bool) :
    D.len.val ((Y.cube u b D F).W (rimCuts true false z)) =
      face (pinCube A H b Y.x Y.d (T.price (Y.h (n+1)))) false z := by
  change D.len.val (D.W.obj (Y.atSet u b (rimCuts true false z))) = _
  rw [atSet,D.wide _ (rim_chord _ _ _ _ _ _ _ _ _) (wide _),rim_pin,
    width_pin _ _ _ _ _ _ _ _ unit]
  rfl

def diagram (unit : ∑ v, T.β v * u v = 1) (wide : Y.isWide u b D)
    (r : Y.Rules u b D F) : Diagram A H T Y.x Y.d b Y.h := by
  let R := Y.cube u b D F
  refine {
    C := D.C
    len := D.len
    W := R.W ∅
    edge := fun i => R.image ∅ (edgeTag n i)
    aux := fun i => R.image ∅ (guardTag n i)
    first := rfl
    last := fun j => R.image ∅ (lastTag n j)
    step := fun i _ => R.square ∅ (guardTag n (i+1)) (guardTag n i) (edgeTag n (i+1))
    rule4 := fun i hi e => R.square_vanish ∅ _ _ _ (r.join i hi e)
    stop := R.square ∅ (lastTag n true) (guardTag n (n+1)) (lastTag n false)
    rule3 := fun e => R.square_vanish ∅ _ _ _ (r.closePair e)
    branch := fun j => R.along ∅ (edgeTag n) (n+1) (lastTag n j)
    monic := R.along_monic ∅ (edgeTag n) (n+1) _ r.pin
    top := ?_
    belowClose := ?_
    belowMark := ?_ }
  · have a := R.forest ∅ (edgeTag n) (n+2) D.len _ r.path
      (Y.upperCorners u b D F unit wide true)
    exact (congrArg (fun S : Subobject (R.W ∅) =>
      Forest D.len (face (fun z => actual A H b (vertex Y.x Y.d z)) true) (cokernel S.arrow))
      (R.path_span ∅ (edgeTag n) (n+1))).mp a
  · exact R.forest {lastTag n false} (edgeTag n) (n+2) D.len _ r.path
      (Y.upperCorners u b D F unit wide false)
  · exact R.forest {lastTag n true} (edgeTag n) (n+2) D.len _ r.path
      (Y.pinCorners u b D F unit wide)
end Family

theorem Geometry.frames (D : Geometry A H T.β) (F : Functions A)
    (u : T.Place → ℝ) (unit : ∑ v, T.β v * u v = 1)
    (rules : ∀ Y : Family n T, ∀ b, Y.isWide u b D → Y.Rules u b D F)
    (base : Edge n → ℝ) : Frames A H base T := by
  intro x d h e cc wc cuts first guards tiny pay
  have ca (i : Edge n) : A.cut (d i) := by
    induction i using Fin.lastCases with
    | last => exact e.symm ▸ cc
    | cast i =>
      rw [← atPath d i]
      exact cuts _ (by omega)
  let Y : Family n T := ⟨x,d,h,e,ca,cc,wc,first,guards,tiny,pay⟩
  obtain ⟨r,hr⟩ := Y.eventuallyWide u base D unit
  refine ⟨fun _ => r, fun t _ large => ?_⟩
  have w := hr t (large (fun _ => false))
  exact ⟨Y.diagram u (lifted base t) D F unit w (rules Y _ w)⟩
end ATG.Cycle.Fine
