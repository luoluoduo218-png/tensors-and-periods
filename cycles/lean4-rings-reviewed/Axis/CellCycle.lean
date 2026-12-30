import Axis.CellFinal
import Axis.CellSpectrum

/-! Both sums are genuine. The printed and the slot routes give the
same all-degree trace statement. At three vertices the support restriction
is automatic. -/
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

variable {W : Diagram n (level K)} (eq : separatedFormula F) (Z : ZeroCount F)
    (w : WideLaw W F.spectrum) (f : ForestLaw W F.spectrum)
    (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))

def Formula (W : Diagram n (level K)) (X : Divisor n (level K)) (F : Models.Continuation U) :=
  Summable (fun z => ‖traceTerm X F z‖) ∧
  HasSum (termAt W X) (lambda W * (poly X F.spectrum univ - ∑' z, traceTerm X F z))

include eq Z w f u o

theorem cycle (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum) : Formula W X F := by
  obtain ⟨a,p⟩ := trace_absolute X Z
  exact ⟨a,by rw [p.tsum_eq]; exact printed eq Z w f d X u o I⟩

theorem cycle_by_cone (A : Corollary65 F) (k : SlotLaw W F.spectrum) : Formula W X F := by
  obtain ⟨a,p⟩ := trace_absolute X Z
  exact ⟨a,by rw [p.tsum_eq]; exact cones eq Z w f X u o (direct F A) k⟩

theorem normalized_cycle (A : Corollary65 F) (k : SlotLaw W F.spectrum) (m : UnitObject W) :
    Summable (fun z => ‖traceTerm X F z‖) ∧
    HasSum (termAt W X) (poly X F.spectrum univ - ∑' z, traceTerm X F z) := by
  obtain ⟨a,p⟩ := cycle_by_cone eq Z w f X u o A k
  exact ⟨a,by rwa [normalized _ m,one_mul] at p⟩

omit w f u o in
theorem triangle {W : Diagram 0 (level K)} (w : WideLaw W F.spectrum)
    (f : ForestLaw W F.spectrum) (X : Divisor 0 (level K))
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))
    (A : Corollary65 F) (k : SlotLaw W F.spectrum) : Formula W X F :=
  cycle_by_cone eq Z w f X (triangle_support X F) o A k

end RimEuler.Cells
