import Axis.Universal
import Axis.Converse
import Axis.Freedom
import Axis.Global

/-! A strict countermodel test, using a single genuine cochain
system on all bands. This family need not satisfy wide inertia. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

open AllPairs.Diagnostic

def chart (X : L.Divisor n (Signed G)) : Σ m, Div n L m :=
  ⟨X.property.choose,X.property.choose_spec.choose⟩

theorem expands (X : L.Divisor n (Signed G)) :
    L.atBand (chart X).1 (chart X).2 = X := Subtype.ext X.property.choose_spec.choose_spec

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω) (r : ℝ)

def score (z : Domain n L) := predict D 1 r (chart z.2).2 z.1

def family (n : ℕ) (L : Level G) := realize (n:=n) (L:=L) (score D r)

theorem evaluate (X : Div n L M) (b : Outside n G) :
    atAll (family D r n L) X b = predict D 1 r X b := by
  rw [family,actual]
  have e := agrees_across b (expands (L.atBand M X))
  exact by_width D 1 r _ b X e.1 e.2.1 e.2.2

variable (h : ∑ v, L.archWeight v = 1)

include h

theorem unit_score (n : ℕ) :
    UnitSections (family D r n L) ∧ normalization (family D r n L) = 1 := by
  apply calibrated
  have s := silent_zero (n:=n) D
  have g := rectangle_forest (L:=L) 0 s
  have t := AllPairs.one 0 s h
  rw [put_zero] at g t
  rw [← actual (score D r) (rectangle n L 0) 0,show realize (n:=n) (L:=L) (score D r) = family D r n L from rfl,
      evaluate,agrees _ _ _ _ _ g,t,one_mul]

theorem forest (n : ℕ) : ForestRR (family D r n L) D := by
  intro _ X b f
  rw [evaluate,agrees _ _ _ _ _ f,(unit_score D r h n).2]

theorem deletion (n : ℕ) : DeletionRR (family D r n L) D := by
  intro _ X b i P _ _
  rw [evaluate,evaluate,delta,(unit_score D r h n).2]

theorem active (n : ℕ) : ActiveForests (family D r n L) D :=
  active_of_print (forest D r h n) (deletion D r h n)
    (fun _ _ b _ => slots (score D r) b _ _)

theorem data (y : Fin n → Signed G) (b : Outside n G) (cy : Background.Null D y)
    (hb : Silent D b) :
    Quantitative.EulerData (core (family D r n L) b y).diagram D 1 := by
  have t := (unit_score D r h n)
  rw [← t.2]
  exact AllPairs.from_active b h y hb cy t.1 (active D r h n)

end RimEuler.Graded
