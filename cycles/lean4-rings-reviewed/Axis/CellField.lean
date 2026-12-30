import Axis.CellValue
import Axis.Energy

/-! Specialization to a common totally imaginary finite Galois field.
The arithmetic normalization is used only when requested separately. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative
namespace RimEuler.Cells
open AllPairs
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ}

theorem mass_archimedean (v : InfinitePlace K) :
    mass (atom (L:=level K) (.place (.inl v))) = (v.mult : ℝ) / Module.finrank ℚ K :=
  mass_place _

theorem mass_finite {q : ℕ} (v : fiber K q) :
    q.Prime ∧ mass (atom (L:=level K) (.place (.inr ⟨q,v⟩))) =
      (localDegree v : ℝ) / Module.finrank ℚ K :=
  ⟨(above v).1,mass_place _⟩

theorem mass_interval (a b : ℝ) (lt : a < b) (g : Gal K) :
    mass (atom (L:=level K) (.time a b lt g)) = (b-a)/Module.finrank ℚ K := by
  rw [mass_time,IsGalois.card_aut_eq_finrank]

variable {W : Diagram n (level K)} (f : ForestLaw W F.spectrum)
  (d : EffectiveLaw W F.spectrum) (a : SlotLaw W F.spectrum)
  (X : Divisor n (level K)) (u : circle X F.spectrum)

def nullOutside (X : Divisor n (level K)) (F : Models.Continuation U) :=
  ∀ e : Label n, (∀ i, e ≠ Sum.inl (.inl i)) → Paper.cost F.spectrum (X.profile e) = 0

theorem nullOutside_iff (Z : ZeroCount F) : nullOutside X F ↔ circle X F.spectrum :=
  ⟨fun p e i => (field_null Z _).mp (p e i),fun p e i => (field_null Z _).mpr (p e i)⟩

include f u

theorem zero_energy (Z : ZeroCount F) (i : Edge n) (z : Paper.cost F.spectrum (rim X i) = 0) :
    HasSum (termAt W X) (lambda W * poly X F.spectrum univ) :=
  forest_zero f X u i ((field_null Z _).mp z)

include d in
theorem arithmetic_data : EulerData
    (core (base W) (other X) (fan X)).diagram F.spectrum (lambda W) :=
  third (arch_total (K:=K)) f d X u

include a in
theorem arithmetic_cone : EulerData
    (core (base W) (other X) (fan X)).diagram F.spectrum (lambda W) :=
  third_by_cone (arch_total (K:=K)) f a X u

include d in
theorem arithmetic_unit (m : UnitObject W) :
    EulerData (core (base W) (other X) (fan X)).diagram F.spectrum 1 :=
  unit_fields (arch_total (K:=K)) X u f d m

end RimEuler.Cells
