import Axis.Guards
import Axis.Normalization
import Pad.Entry

/-! A ring with arbitrary fixed zero-packet auxiliary profiles.
No assumption on their masses or actual thicknesses. -/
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

theorem clear_width (X : Div n (level K) M) :
    fullWidth (level K) M (Background.clearChords X) = width X := by
  rw [← width_full (X:=Background.clearChords X) rfl,
    ← Background.keep_width X.chord (arch_total (K:=K)) (Background.clearChords X),
    Background.back]

theorem cycle_clean (I : Book2283 F.spectrum) (eq : separatedFormula F) (Z : ZeroCount F)
    (s : Sources Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : SlotBridge.Frame Q.diagram)
    (X : Div n (level K) M) (c : Clean F.spectrum X) :
    atDiv Q.diagram X = unitLength Q.diagram *
      (Fields.matching F.spectrum (width X) X.rim - traceSum F.spectrum X.rim) := by
  obtain ⟨k,C,t⟩ := ((book_iff _).mp I).fixed
  have norm := arch_total (K:=K)
  have e := Background.transported X.chord c norm Q w s
  have v : SlotBridge.Volume (Background.pull X.chord Q).diagram F.spectrum :=
    ⟨Background.inertia X.chord Q c norm w,Rebase.frame X.chord (chordCharge X.chord) Q o⟩
  have g := cycle_of_volume eq Z (index k) (t.onLevel Z) _ (scale_nn Q.diagram)
    ((order_free _).mpr e) v M (Background.clearChords X) rfl
  rw [clear_width] at g
  simpa only [Background.back] using
    ((Background.at_pull X.chord Q (Background.clearChords X)).symm.trans g)

/-- Same graph and widths as the book. No reindexing of the input
divisor is visible in the result. -/
theorem cycle_paper (I : Book2283 F.spectrum) (eq : separatedFormula F) (Z : ZeroCount F)
    (s : Sources Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (c : Clean F.spectrum X) :
    Q.diagram.euler ((level K).atBand M X) = unitLength Q.diagram *
      (Paper.matching F.spectrum X univ - traceSum F.spectrum X.rim) := by
  rw [match_eq _ _ c,value_all]
  exact cycle_clean Q I eq Z s w o.frame X c

theorem cycle_artin (I : Corollary65 F) (eq : separatedFormula F) (Z : ZeroCount F)
    (s : Sources Q.diagram F.spectrum)
    (w : Inertia Q.diagram F.spectrum) (o : Original Q.diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (c : Clean F.spectrum X) :
    Q.diagram.euler ((level K).atBand M X) = unitLength Q.diagram *
      (Paper.matching F.spectrum X univ - traceSum F.spectrum X.rim) :=
  cycle_paper Q (direct F I) eq Z s w o X c


end RimEuler
