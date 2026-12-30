import Axis.Compare
import Pad.Entry

/-! No free scale, EulerData, controls, chosen order or Padding on
either number-field path. The measured H⁰ is that of Q itself. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative

namespace RimEuler
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ} {M : ℝ}
    {R : Complexes n (seam (Gal K)) (level K)}

open Paper
variable (Q : Raw n (seam (Gal K)) (level K))

theorem field_print (B : ForestRR Q.diagram F.spectrum) (H : DeletionRR Q.diagram F.spectrum) :
    EulerData Q.diagram F.spectrum (unitLength Q.diagram) :=
  from_print B H (arch_total (K:=K))

theorem field_active (H : ActiveForests Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) :
    EulerData Q.diagram F.spectrum (unitLength Q.diagram) :=
  from_active H (arch_total (K:=K)) w

theorem cycle_print (I : Book2283 F.spectrum) (eq : separatedFormula F) (Z : ZeroCount F)
    (B : ForestRR Q.diagram F.spectrum) (H : DeletionRR Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (hc : X.chord = 0) :
    atDiv Q.diagram X = unitLength Q.diagram *
      (Fields.matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_book I eq Z Q (scale_nn _) (field_print Q B H) w o M X hc

theorem cycle_actual (I : Book2283 F.spectrum) (eq : separatedFormula F) (Z : ZeroCount F)
    (H : ActiveForests Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (hc : X.chord = 0) :
    atDiv Q.diagram X = unitLength Q.diagram *
      (Fields.matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_book I eq Z Q (scale_nn _) (field_active Q H w) w o M X hc

theorem triangle_actual (Q : Raw 0 (seam (Gal K)) (level K))
    (I : Corollary65 F) (eq : separatedFormula F) (Z : ZeroCount F)
    (H : ActiveForests Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div 0 (level K) M) :
    atDiv Q.diagram X = unitLength Q.diagram *
      (Fields.matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_actual Q (direct F I) eq Z H w o X (triangle_chord X)

theorem triangle_print (Q : Raw 0 (seam (Gal K)) (level K))
    (I : Corollary65 F) (eq : separatedFormula F) (Z : ZeroCount F)
    (B : ForestRR Q.diagram F.spectrum) (H : DeletionRR Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div 0 (level K) M) :
    atDiv Q.diagram X = unitLength Q.diagram *
      (Fields.matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) :=
  cycle_print Q (direct F I) eq Z B H w o X (triangle_chord X)


end RimEuler
