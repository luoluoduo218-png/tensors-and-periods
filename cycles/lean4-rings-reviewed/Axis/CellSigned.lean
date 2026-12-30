import Axis.CellSlot

/-! Vol. I L9472–9480. The two effective differences have the same
top even when a time interval overlaps several intervals of opposite sign. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {W : Diagram n L} {D : Spectrum G Ω} (d : EffectiveLaw W D)
    (X : Divisor n L)

omit [MeasurableSingletonClass G] in
def remainder (W : Diagram n L) (X : Divisor n L) (D : Spectrum G Ω) :=
  chi W X - lambda W * poly X D univ

include d

omit [MeasurableSingletonClass G] in
theorem signed_delta (i : Edge n) (P : Pole L) (g : Erasable X i D) :
    chi W (increase X i P) - chi W X =
      lambda W * mass P * poly X D (univ.erase i) := by
  obtain ⟨A,B,a,b,e⟩ := split P
  have u := effective_value X i A d a g
  have v := effective_value (increase X i P) i B d b g
  rw [twice,show P+B = A by rw [e,sub_add_cancel],erased] at v
  rw [show mass P = mass A - mass B by rw [e,mass_sub]]
  linear_combination u - v

omit [MeasurableSingletonClass G] in
theorem invariant (Y : Divisor n L) (r : X.profile = Y.profile)
    (g : ∀ i, X.pole i ≠ Y.pole i → Erasable X i D) :
    remainder W Y D = remainder W X D := by
  let Z (U : Finset (Edge n)) : Divisor n L :=
    ⟨fun j => if j ∈ U then Y.pole j else X.pole j,X.profile⟩
  have step (U : Finset (Edge n)) : remainder W (Z U) D = remainder W X D := by
    induction U using Finset.induction_on with
    | empty =>
      rw [show Z ∅ = X from Divisor.ext (funext fun _ => by simp [Z]) rfl]
    | @insert i U ne ih =>
      by_cases eq : X.pole i = Y.pole i
      · have e : Z (insert i U) = Z U := by
          refine Divisor.ext ?_ rfl
          funext j
          by_cases t : j = i <;> simp [Z,t,eq]
        rwa [e]
      let P := (Z (insert i U)).pole i - (Z U).pole i
      have a : increase (Z U) i P = Z (insert i U) :=
        increase_eq _ _ _ rfl fun j t => by simp [Z,t]
      rw [← a,← ih]
      have u := signed_delta d (Z U) i P (g i eq)
      rw [mul_assoc,← derivative] at u
      unfold remainder
      linarith
  rw [← show Z univ = Y from Divisor.ext (funext fun _ => by simp [Z]) r]
  exact step _

theorem equation_four (u : circle X D) (i : Edge n) (P : Pole L) :
    HasSum (fun j => termAt W (increase X i P) j - termAt W X j)
      (lambda W * mass P * poly X D (univ.erase i)) := by
  have g := (Graph.subcriterion _ _ (simple X D)).mp (breaks_at X D u i)
  rw [← signed_delta d X i P g]
  exact (sums W _).sub (sums W _)

theorem ignore_poles (u : circle X D) (Y : Divisor n L) (r : X.profile = Y.profile) :
    remainder W Y D = remainder W X D :=
  invariant d X Y r fun i _ => (Graph.subcriterion _ _ (simple X D)).mp (breaks_at X D u i)

/-- Only the Euler values are transported in this step.
No quasi-isomorphism between twists with equal masses is required. -/
theorem compressed (u : circle X D) (h : ∑ v, L.archWeight v = 1) :
    chi W X = atAll (base W) (pinTable X) (other X) := by
  have z := ignore_poles d X u (pinOnly X) (keep_profiles X).symm
  rw [remainder,poly_keep X D h,remainder] at z
  exact (sub_left_inj.mp z).symm

end RimEuler.Cells
