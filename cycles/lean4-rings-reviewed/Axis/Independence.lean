import Axis.Strict
import Axis.CircleTrial

/-! Sharp boundary of the third gap. For any prescribed Euler
number, one can satisfy both upstream forest interfaces on actual
complexes with λ = 1 at every fixed live rim. These systems fail
wide inertia. The result does not produce arithmetic frames. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

open AllPairs.Diagnostic

def Admissible [MeasurableSpace G] (S : System n L) (D : Spectrum G Ω) :=
  UnitSections S ∧ normalization S = 1 ∧
    ActiveForests S D ∧ ForestRR S D ∧ DeletionRR S D ∧
    (∀ b, SlotFinite (restrict S b).diagram) ∧
    (∀ (b : Outside n G) (y : Fin n → Signed G), Silent D b → Background.Null D y →
      Quantitative.EulerData (core S b y).diagram D 1) ∧ ¬ WideRule S D

theorem arbitrary_value [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : Spectrum G Ω) (h : ∑ v, L.archWeight v = 1)
    (X : Div n L M) (b : Outside n G) (u : RimOnly D X b)
    (z : ∀ i, D.fourier (X.rim i) ≠ 0) (a : ℝ) :
    ∃ S : System.{0,0} n L, Admissible S D ∧ atAll S X b = a := by
  let r := a - predict D 1 0 X b
  obtain ⟨p,q⟩ := unit_score D r h n
  refine ⟨family D r n L,⟨p,q,active D r h n,forest D r h n,deletion D r h n,
    slots (score D r),fun b y t c => data D r h y b c t,fails_wide D r h n⟩,?_⟩
  rw [evaluate]
  exact sub_left_inj.mp (free_constant D 1 r X b u z)

local instance measureTest : MeasurableSpace Two := ⊤
local instance singletonTest : MeasurableSingletonClass Two := ⟨fun _ => trivial⟩

theorem example_all (v : Edge n → ℝ) (a : ℝ) :
    ∃ S : System.{0,0} n layer, Admissible S sample ∧ atAll S (cycleInput v) 0 = a :=
by
  have u : RimOnly sample (cycleInput v) 0 := by
    apply (rim_iff _ _ _).mpr
    exact ⟨clean_zero sample rfl,silent_zero sample⟩
  have z : ∀ i, sample.fourier ((cycleInput v).rim i) ≠ 0 := fun _ => live_input
  exact arbitrary_value sample normalized (cycleInput v) 0 u z a

end RimEuler.Graded
