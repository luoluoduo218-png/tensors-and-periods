import Axis.CellCycle
import Conv.Polar
import Trace.Sign

/-! The complete statement (2) and the estimate (3) on the original
complex and genuine signed convolutions. No use of §7 or of examples. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

open Quantitative
variable {W : Diagram n (level K)}
section Series
variable {X : Divisor n (level K)}

/-- Raw complex trace of the integral matrices. -/
def onZeros (X : Divisor n (level K)) (F : Models.Continuation U) (z : F.Occurrence) : ℂ :=
  (List.ofFn (fun i : Edge n =>
    if i = 0 then Matrix.conjTranspose (Paper.transform F.spectrum (rim X i.rev) z)
    else Paper.transform F.spectrum (rim X i.rev) z)).prod.trace

theorem onZeros_eq : onZeros X F = complexTerm F.spectrum (rim X) := by
  funext z
  simp only [onZeros,complexTerm,Paper.transform_eq]

def T (X : Divisor n (level K)) (F : Models.Continuation U) : ℝ :=
  polar F.spectrum (path (rim X)) (rim X (close n))

def Manuscript (W : Diagram n (level K)) (X : Divisor n (level K))
    (F : Models.Continuation U) (l : ℝ) : Prop :=
  HasSum (termAt W X) (l * (poly X F.spectrum univ - T X F)) ∧
  T X F = (∑' z, onZeros X F z).re ∧
  Summable (fun z => ‖onZeros X F z‖) ∧
  (∑' z, ‖onZeros X F z‖) ≤ ∏ i, packetNorm F.spectrum (rim X i) ∧
  |T X F| ≤ ∏ i, packetNorm F.spectrum (rim X i)

variable (Z : ZeroCount F)
include Z

theorem trace_eq : T X F = traceSum F.spectrum (rim X) :=
  (trace_polar F.spectrum Z.energy_converges _).symm

theorem of_formula (h : Formula W X F) : Manuscript W X F (lambda W) := by
  have s : SquareSummable F.spectrum := Z.energy_converges
  have t := h.2
  rw [(trace_absolute X Z).2.tsum_eq] at t
  unfold Manuscript
  rw [onZeros_eq,trace_eq Z]
  exact ⟨t,(real_complexTrace s _).symm,complex_absolute s _,absolute_bound s _,trace_bound s _⟩

end Series

variable (Z : ZeroCount F)
include Z
variable (e : separatedFormula F) (w : WideLaw W F.spectrum) (f : ForestLaw W F.spectrum)
    (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))

include e w f u o

theorem equation_two (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum) :
    Manuscript W X F (lambda W) :=
  of_formula Z (Cells.cycle e Z w f X u o I d)

theorem equation_two_by_cone (A : Corollary65 F) (s : SlotLaw W F.spectrum) :
    Manuscript W X F (lambda W) :=
  of_formula Z (cycle_by_cone e Z w f X u o A s)

theorem arithmetic_two (A : Corollary65 F) (s : SlotLaw W F.spectrum) (m : UnitObject W) :
    Manuscript W X F 1 := by
  rw [← normalized W m]
  exact equation_two_by_cone Z e w f X u o A s

theorem subtractive (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum)
    (b : Edge n → Signed (Gal K)) (hb : rim X = -b) :
    chi W X - lambda W * poly X F.spectrum univ =
      (-1 : ℝ)^(n+3+1) * lambda W * polar F.spectrum (path b) (b (close n)) := by
  have t := (sums W X).unique (equation_two Z e w f X u o I d).1
  rw [t,trace_eq Z,hb,← trace_polar F.spectrum Z.energy_converges,
    ← subtractive_correction]
  ring

omit u w f o in
theorem triangle_two {R : Diagram 0 (level K)}
    (h : WideLaw R F.spectrum) (k : ForestLaw R F.spectrum) (Y : Divisor 0 (level K))
    (g : Original (restrict (base R) (other Y)).diagram (functions_spec (Gal K)))
    (A : Corollary65 F) (s : SlotLaw R F.spectrum) : Manuscript R Y F (lambda R) :=
  of_formula Z (Cells.triangle e Z h k Y g A s)

end RingPaper
