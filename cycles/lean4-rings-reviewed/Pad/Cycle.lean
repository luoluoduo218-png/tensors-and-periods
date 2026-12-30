import Pad.Order
import Pad.Euler
import Slots.FromFrame

/-! No Padding, loss index, controls, availability or choice of lifts in
the inputs. The two external interpolation statements are alternatives. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset MeasureTheory SlotBridge

namespace ATG.Cycle.Fine.Fields
open Analytic Quantitative
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

theorem cycle_fixed {k : ℕ} {C : ℕ → ℝ} (I : Fixed F.spectrum k C)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_of_frame eq Z (index k) (I.onLevel Z) Q hs ((order_free _).mpr e) w o M X hc

theorem cycle_volumeI (H : VolumeI F.spectrum)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) := by
  obtain ⟨_,_,I⟩ := H.fixed
  exact cycle_fixed I eq Z Q hs e w o M X hc

theorem triangle_volumeI (H : VolumeI F.spectrum)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_volumeI H eq Z Q hs e w o M X (triangle_chord X)

theorem cycle_artin65 (H : Artin65 F)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_volumeI (volume_of_artin F H) eq Z Q hs e w o M X hc

theorem triangle_artin65 (H : Artin65 F)
    (eq : separatedFormula F) (Z : ZeroCount F)
    (Q : Raw 0 (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (e : EulerData Q.diagram F.spectrum s)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (M : ℝ) (X : Twist 0 (Signed (Gal K)) ((level K).At M)) :
    Q.diagram.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  triangle_volumeI (volume_of_artin F H) eq Z Q hs e w o M X

end ATG.Cycle.Fine.Fields
