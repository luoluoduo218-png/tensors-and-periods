import Places.Mass
import Ring.Framework
import Conv.Lift
import Trace.Absolute
/-! Pull back the entire divisor. The elementary result applies even if
the chosen representatives of the irreducible types have different bases.
Only the single-seam Weil form of Vol. I L764–766 is required here. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

variable {G H Ω Γ : Type} [Group G] [Fintype G] [Group H] [Fintype H]
  {L : Level G} {M : Level H} {π : H →* G}

structure Projection (π : H →* G) (L : Level G) (M : Level H) where
  onto : Function.Surjective π
  restrict : M.All → L.All
  finite : ∀ v, (restrict ⁻¹' {v}).Finite
  weight : ∀ v, ∑ w ∈ (finite v).toFinset, placeWeight M w = placeWeight L v

def SameWeil (π : H →* G) (D : Spectrum G Ω) (R : Spectrum H Γ) :=
  ∀ a, quadratic R (liftSigned π a) = quadratic D a

namespace Projection
variable (q : Projection π L M) (X : Divisor n L)

def inflate : Divisor n M :=
  ⟨fun i => PlaceLift.up π q.onto q.restrict q.finite (X.pole i),
    fun e => liftSigned π (X.profile e)⟩

omit [Fintype G] in
theorem inflate_rim :
    rim (q.inflate X) = fun i => liftSigned π (rim X i) := rfl

omit [Fintype G] in
theorem compose {J : Type} [Group J] [Fintype J] {N : Level J} {ρ : J →* H}
    (r : Projection ρ M N) (s : Projection (π.comp ρ) L N)
    (h : s.restrict = q.restrict ∘ r.restrict) : r.inflate (q.inflate X) = s.inflate X := by
  refine Divisor.ext (funext fun i => ?_) rfl
  apply Subtype.ext
  funext x
  cases x <;> simp [inflate,PlaceLift.up,PlaceLift.point,h]

variable {D : Spectrum G Ω} {R : Spectrum H Γ} (h : SameWeil π D R)

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H]

theorem widths : widthsOf (q.inflate X) = widthsOf X := by
  funext i
  simp only [widthsOf,inflate,PlaceLift.mass_up π q.onto q.restrict q.finite q.weight,Cells.fees,
    lift_mu π q.onto,lift_nu π q.onto]

include h
omit [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem costs_eq : costs R (rim (q.inflate X)) = costs D (rim X) :=
  funext fun i => h (rim X i)

omit [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem correction :
    polar R (path (rim (q.inflate X))) (rim (q.inflate X) (close n)) =
      polar D (path (rim X)) (rim X (close n)) := by
  rw [inflate_rim,path_lift π q.onto]
  simp only [polar,← lift_add,h _]

variable (a : SquareSummable D) (b : SquareSummable R)
include a b

omit [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem trace :
    traceSum R (rim (q.inflate X)) = traceSum D (rim X) := by
  rw [trace_polar _ b,trace_polar _ a]
  exact q.correction X h

omit [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem support (e : Label n) :
    R.fourier ((q.inflate X).profile e) = 0 ↔ D.fourier (X.profile e) = 0 := by
  rw [← null_iff _ _ (b _),← null_iff _ _ (a _)]
  exact iff_of_eq (congrArg (· = 0) (h (X.profile e)))

omit [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem circle_iff : circle (q.inflate X) R ↔ circle X D :=
  ⟨fun c e i => (q.support X h a b e).mp (c e i),
   fun c e i => (q.support X h a b e).mpr (c e i)⟩

theorem matching (S : Finset (Edge n)) : poly (q.inflate X) R S = poly X D S := by
  have e : Cells.energy (q.inflate X) R = Cells.energy X D := by
    funext p
    simp only [Cells.energy,Paper.cost_eq,inflate,h _]
  have g : Cells.graph (q.inflate X) R = Cells.graph X D := by
    classical
    unfold Cells.graph
    congr 1
    apply filter_congr
    intro i _
    rw [Paper.transform_eq,Paper.transform_eq]
    exact not_congr (q.support X h a b i)
  rw [poly,q.widths,e,g]
  rfl

end Projection
end RingPaper
