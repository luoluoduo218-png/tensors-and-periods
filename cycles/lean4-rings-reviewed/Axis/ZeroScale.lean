import Axis.Controls
import Axis.Sample

/-! A live test for the allowed λ = 0 case on a nonzero object.
Turning on the usual dimension makes the same functor fail. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {m : ℝ}
    {L : Level G} (h : ∑ v, L.archWeight v = 1) (D : Spectrum G Ω)

def trivialLength : Length Obj where
  val _ := 0
  nn _ := le_rfl
  zero _ _ := rfl
  iso _ := rfl
  exact _ := rfl

def flat (n : ℕ) (L : Level G) : System n L :=
  { constant n L line with len := trivialLength }

theorem flat_wide : WideRule (flat n L) D := by
  intro _ _ _ _ _ _ _ _ _ _ j hj
  exact outside line j hj.ne'

theorem vanish_length {Y : CochainComplex Ambient ℤ} (a : FiniteH inc Y) (k : ℕ) :
    euler trivialLength k a = 0 := by simp [euler,alt,trivialLength]

theorem impossible_data (L : Level G) (n : ℕ) (s : ℝ) :
    ¬Quantitative.EulerData (restrict (constant n L line) 0).diagram D s := by
  intro a
  have p := a.forest 0 0 0 (map_zero _)
  have r : χ (restrict (constant n L line) 0).diagram 0 0 = 1 :=
    (actual line (normalForm L 0 0) 0).trans one
  have e : RimEuler.support D (0 : Edge n → Signed G) = ∅ := by ext i; simp [live]
  rw [r,← written,empty_graph (by rw [e,induced_all]),
    prod_eq_zero (mem_univ (0 : Edge n)) rfl,mul_zero] at p
  exact one_ne_zero p

variable [MeasurableSpace G] [MeasurableSingletonClass G]

omit [MeasurableSingletonClass G] in
theorem flat_active : ActiveForests (flat n L) D := by
  intro m q X b
  refine ⟨0,fun Y c _ _ => ?_⟩
  rw [zero_mul]
  cases q with
  | none => exact ⟨finiteH line,vanish_length _ _⟩
  | some p =>
    obtain ⟨v⟩ := finite_slot line p Y
    exact ⟨v,vanish_length _ _⟩

include h in
theorem flat_works (v : Fin n → Signed G) (b : Outside n G) (c : Background.Null D v)
    (t : Silent D b) : Quantitative.EulerData (core (flat n L) b v).diagram D 0 :=
  AllPairs.from_active b h v t c (unit_higher h (flat_wide D)) (flat_active D)

open AllPairs.Diagnostic
local instance measureTest : MeasurableSpace Two := ⊤
local instance singletonTest : MeasurableSingletonClass Two := ⟨fun _ => trivial⟩

theorem run (n : ℕ) :
    Quantitative.EulerData (core (flat n layer) (fun _ => copy quiet)
      (fun _ => copy quiet)).diagram sample 0 ∧
    WideRule (constant n layer line) sample ∧ SlotFinite (restrict (constant n layer line) 0).diagram ∧
    ¬Sources (constant n layer line) sample ∧
    ∀ r, ¬Quantitative.EulerData (restrict (constant n layer line) 0).diagram sample r := by
  refine ⟨flat_works normalized sample _ _ (fun _ => quiet_packet) (fun _ => quiet_packet),
    wide _ _,finite_slot _,?_,impossible_data _ _ _⟩
  exact fun a => a.elim (fail_active normalized sample n) (fun f => fail_deletion normalized sample n f.2)

end RimEuler.Vector
