import Axis.CellConverse
import Axis.Strict

/-! Realization test on the enlarged space of *functions* on all cells.
Only the test category of graded finite vector spaces is used here. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Test
open Graded

theorem antisymmetric {X Y : Divisor n L} (a : LEq X Y) (b : LEq Y X) : X = Y := by
  refine Divisor.ext ?_ ?_
  · funext i
    exact Subtype.ext (funext fun s => le_antisymm (a.1 i s) (b.1 i s))
  · funext e g
    exact Subtype.ext (funext fun s => le_antisymm (a.2 e s g) (b.2 e s g))

variable (t : Divisor n L → ℝ)

def build : Cells.Diagram n L where
  C := Gr
  len := size
  Big := Gr
  embed := 𝟭 Gr
  R X := model (t X)
  finite X j := ⟨term (t X) j,⟨(read _ _).symm⟩⟩
  up {X Y} _ := move t X Y
  ident := Graded.same t
  comp {X Y Z} a b := by
    apply transit
    rintro rfl
    exact antisymmetric a b
  amplitude _ j hj := outside _ j (by omega)
  single {X Y} _ _ := Lines.neg_zero _ (outside _ _ (by decide)) (inj t X Y)

theorem read_value (X : Divisor n L) : chi (build t) X = t X :=
  (unique (F:=𝟭 Gr) size (n+4) (finiteH (build t) X) (values _)).trans
    (total _ (n+1))

theorem measured_unit : UnitObject (build t) :=
  ⟨_,zero_section (t (reference n L)),⟨Iso.refl _⟩⟩

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω) (r : ℝ)

omit [MeasurableSingletonClass G] in
theorem finite_slots : FiniteCuts (build t) D :=
  fun _ _ _ _ _ => ⟨fun _ => ⟨_,Iso.refl _⟩⟩

open scoped Classical in
def value (X : Divisor n L) :=
  poly X D univ + if Graph.forest (graph X D) then 0 else r

def exampleDiagram (n : ℕ) (L : Level G) := build (n:=n) (L:=L) (value D r)

omit [MeasurableSingletonClass G] in
theorem unit_eq (n : ℕ) (L : Level G) : lambda (exampleDiagram D r n L) = 1 :=
  Cells.normalized _ (measured_unit _)

omit [MeasurableSingletonClass G] in
theorem forest (n : ℕ) (L : Level G) : ForestLaw (exampleDiagram D r n L) D := by
  intro X u
  have e := (Graph.criterion (simple X D)).mpr u
  have h := sums (exampleDiagram D r n L) X
  rw [exampleDiagram,read_value,value,if_pos e,add_zero] at h
  rwa [unit_eq,one_mul]

omit [MeasurableSingletonClass G] in
theorem deletion (n : ℕ) (L : Level G) : EffectiveLaw (exampleDiagram D r n L) D := by
  intro X i P _ _
  have k : graph (increase X i P) D = graph X D := rfl
  have h := (sums (exampleDiagram D r n L) (increase X i P)).sub (sums (exampleDiagram D r n L) X)
  rw [exampleDiagram,read_value,read_value,value,value,k,add_sub_add_right_eq_sub,derivative] at h
  rwa [unit_eq,one_mul]

omit [MeasurableSingletonClass G] in
theorem slot_law (n : ℕ) (L : Level G) : SlotLaw (exampleDiagram D r n L) D :=
  reverse _ _ (deletion _ _ _ _) (finite_slots _ D)

end Test

end RimEuler.Cells
