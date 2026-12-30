import Slots.Assemble
import CycleInputs

/-!
Relative ring and triangle statements with the previous quotient-map
hypotheses removed. The separate arithmetic and Euler premises are
spelled out. No Artin analytic theorem is re-proved or imported as an axiom.
-/
set_option autoImplicit false
noncomputable section
open NumberField Finset MeasureTheory SlotBridge
namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

theorem cycle_of_volume (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (R : Complexes n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerInputs R (Z.space k) s)
    (v : Volume R F.spectrum)
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    R.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_separated eq Z k T R hs (e.deletion v.wide)
    (v.laws _ T (arch_total (K:=K))) M X hc

theorem triangle_of_volume (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (R : Complexes 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerInputs R (Z.space k) s)
    (v : Volume R F.spectrum)
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    R.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_volume eq Z k T R hs e v M X (triangle_chord X)

end ATG.Cycle.Fine.Fields
