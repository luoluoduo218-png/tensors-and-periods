import Ring.Extension
import Ring.Main
import Places.Arch

/-! A genuine finite Galois tower. Even the function giving each prime
below a place, its finite fibres and the sums of local degrees are
evaluated in the number-field model. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] [Fintype I] {V : Models E I} {B : Models.Continuation V}
    {π : Gal E →* Gal K}

section
variable (K E : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E]

def down : Projection (PlaceLift.restrict K E) (level K) (level E) :=
  ⟨PlaceLift.restrict_surj K E,PlaceLift.places K E,PlaceLift.finite K E,PlaceLift.weights K E⟩

end

variable [Algebra K E] {W : Diagram n (level K)} {R : Diagram n (level E)}
    (X : Divisor n (level K))

def Compatible (W : Diagram n (level K)) (R : Diagram n (level E))
    (F : Models.Continuation U) (B : Models.Continuation V) : Prop :=
  let Y := (down K E).inflate X
  widthsOf Y = widthsOf X ∧
  (∀ S, poly Y B.spectrum S = poly X F.spectrum S) ∧
  circle Y B.spectrum ∧ T Y B = T X F ∧
  Manuscript W X F (lambda W) ∧ Manuscript R Y B (lambda R) ∧
  lambda W * chi R Y = lambda R * chi W X ∧
  (UnitObject W → UnitObject R → chi R Y = chi W X)

variable (a : FrameInput W F (other X)) (b : FrameInput R B (other ((down K E).inflate X)))
    (u : circle X F.spectrum)

include a b u

theorem levels (energy : SameWeil (PlaceLift.restrict K E) F.spectrum B.spectrum) :
    Compatible X W R F B := by
  let q := down K E
  have v := (q.circle_iff X energy a.count.energy_converges b.count.energy_converges).mpr u
  have f := q.matching X energy a.count.energy_converges b.count.energy_converges
  have c : T (q.inflate X) B = T X F := q.correction X energy
  have lo := equation_two a.count a.formula (subset_wide a.inertia) a.forest X u
    a.guards a.interpolation a.deletion
  have hi := equation_two b.count b.formula (subset_wide b.inertia) b.forest (q.inflate X) v
    b.guards b.interpolation b.deletion
  refine ⟨q.widths X,f,v,c,lo,hi,?_⟩
  have z := (sums R (q.inflate X)).unique hi.1
  rw [f,c] at z
  have y := (sums W X).unique lo.1
  change lambda W * chi R (q.inflate X) = _ ∧ _
  constructor
  · rw [z,y,mul_left_comm]
  · intro l r
    rw [normalized W l] at y
    rw [normalized R r] at z
    exact z.trans y.symm

theorem levels_by_types (d : OldTypes (PlaceLift.restrict K E) F B) :
    Compatible X W R F B ∧
    (∑' z, onZeros ((down K E).inflate X) B z) = ∑' z, onZeros X F z := by
  refine ⟨levels X a b u (d.sameWeil (PlaceLift.restrict_surj K E)),?_⟩
  rw [onZeros_eq,onZeros_eq]
  exact d.trace_complex (PlaceLift.restrict_surj K E) (rim X)

end RingPaper
