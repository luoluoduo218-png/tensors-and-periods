import Axis.CellField
import Axis.Clean
import Pad.Entry

/-! Manuscript (2), trace form. This proof calls the Euler bridge for the
full divisor, the original cut transfers and the quantitative interpolation
route directly. The all-degree sum is for the original complex. -/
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
    (d : EffectiveLaw W F.spectrum) (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))

include eq Z w f d u o

theorem printed (I : Book2283 F.spectrum) :
    HasSum (termAt W X) (lambda W * (poly X F.spectrum univ - traceSum F.spectrum (rim X))) := by
  have h := arch_total (K:=K)
  obtain ⟨k,C,t⟩ := ((book_iff _).mp I).fixed
  have e := arithmetic_data f d X u
  let Q := core (base W) (other X) (fan X)
  have g := Rebase.frame 0 (fee (other X)) (restrict (base W) (other X)) o.frame
  have v : SlotBridge.Volume Q.diagram F.spectrum :=
    ⟨inertia_chart h X u w,
      Rebase.frame (fan X) (chordCharge (fan X)) (pull (base W) (other X)) g⟩
  have l : 0 ≤ lambda W := W.len.nn _
  have z := cycle_of_volume eq Z (index k) (t.onLevel Z) Q.diagram l
    ((order_free _).mpr e) v 0 (normalForm (level K) (widthsOf X) (rim X)) rfl
  rw [full_normal h] at z
  rw [poly_identity h X u]
  exact (show χ Q.diagram (widthsOf X) (rim X) = lambda W *
      (intrinsic F.spectrum (widthsOf X) (rim X) - traceSum F.spectrum (rim X)) from z) ▸
    original_width h d X u

omit d in
theorem cones (I : Book2283 F.spectrum) (a : SlotLaw W F.spectrum) :
    HasSum (termAt W X) (lambda W * (poly X F.spectrum univ - traceSum F.spectrum (rim X))) :=
  printed eq Z w f (from_slot (arch_total (K:=K)) f a) X u o I

theorem corollary (A : Corollary65 F) :
    HasSum (termAt W X) (lambda W * (poly X F.spectrum univ - traceSum F.spectrum (rim X))) :=
  printed eq Z w f d X u o (direct F A)

theorem arithmetic (A : Corollary65 F) (m : UnitObject W) :
    HasSum (termAt W X) (poly X F.spectrum univ - traceSum F.spectrum (rim X)) := by
  have p := corollary eq Z w f d X u o A
  rwa [normalized W m,one_mul] at p

omit u in
theorem by_energy (A : Corollary65 F) (p : nullOutside X F) :
    HasSum (termAt W X) (lambda W * (poly X F.spectrum univ - traceSum F.spectrum (rim X))) :=
  corollary eq Z w f d X ((nullOutside_iff X Z).mp p) o A

theorem finite_sum (I : Book2283 F.spectrum) :
    (∑ j ∈ range (n+4), (-1:ℝ)^j * W.len.val (finiteH W X j).small) =
      lambda W * (poly X F.spectrum univ - traceSum F.spectrum (rim X)) :=
  (sums W X).unique (printed eq Z w f d X u o I)

end RimEuler.Cells
