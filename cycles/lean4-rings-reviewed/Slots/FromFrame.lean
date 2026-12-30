import Slots.Original
import Slots.Raw
import Slots.Ring

/-! Strongest ring entry points. Even the original corner
monomorphisms are proved inside Lean from the one-cut bound. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset MeasureTheory SlotBridge

namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

theorem cycle_of_frame (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerInputs Q.diagram (Z.space k) s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_volume eq Z k T Q.diagram hs e ⟨w,o.frame⟩ M X hc

theorem triangle_of_frame (eq : separatedFormula F) (Z : ZeroCount F) (k : ℕ)
    (T : Padding (Z.space k)) (Q : Raw 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerInputs Q.diagram (Z.space k) s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_frame eq Z k T Q hs e w o M X (triangle_chord X)

end ATG.Cycle.Fine.Fields
