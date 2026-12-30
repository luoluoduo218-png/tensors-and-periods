import Pad.Direct
import Pad.Cycle

/-! Public entries for the actual product integral statements. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset MeasureTheory SlotBridge

namespace ATG.Cycle.Fine.Fields
open Analytic Quantitative
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

theorem cycle_book (H : Book2283 F.spectrum)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_volumeI ((book_iff _).mp H) eq Z Q hs e w o M X hc

theorem triangle_book (H : Book2283 F.spectrum)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_book H eq Z Q hs e w o M X (triangle_chord X)

theorem cycle_corollary (H : Corollary65 F)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_book (direct F H) eq Z Q hs e w o M X hc

theorem triangle_corollary (H : Corollary65 F)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_corollary H eq Z Q hs e w o M X (triangle_chord X)

end ATG.Cycle.Fine.Fields
