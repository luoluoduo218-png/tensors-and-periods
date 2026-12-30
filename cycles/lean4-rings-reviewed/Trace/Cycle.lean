import Trace.Sign
import Axis.CellCycle

/-! The two cell arguments and the original integral matrices. The right side
uses the real part of one absolutely convergent complex series (§§2,3,6). -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper
attribute [local instance] discrete atoms
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ}

theorem integral_term [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω) (x : Edge n → Signed G) (z : Ω) :
    complexTerm D x z = (List.ofFn (fun i : Edge n =>
      if i = 0 then Matrix.conjTranspose (Paper.transform D (x i.rev) z)
      else Paper.transform D (x i.rev) z)).prod.trace := by
  simp only [Paper.transform_eq,complexTerm]

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {W : Cells.Diagram n (level K)} {X : Divisor n (level K)}

def ComplexFormula (W : Cells.Diagram n (level K)) (X : Divisor n (level K))
    (F : Models.Continuation U) : Prop :=
  Summable (fun z => ‖complexTerm F.spectrum (rim X) z‖) ∧
  HasSum (termAt W X) (lambda W * (poly X F.spectrum univ -
    (complexTrace F.spectrum (rim X)).re))

theorem complex_of_formula (Z : ZeroCount F) (a : Formula W X F) : ComplexFormula W X F := by
  refine ⟨complex_absolute Z.energy_converges _,?_⟩
  rw [real_complexTrace Z.energy_converges, ← (trace_absolute X Z).2.tsum_eq]
  exact a.2

theorem subtractive_cycle (Z : ZeroCount F) (a : Formula W X F)
    (x : Edge n → Signed (Gal K)) (h : rim X = -x) :
    HasSum (termAt W X) (lambda W * poly X F.spectrum univ +
      (-1:ℝ) ^ (n+3+1) * lambda W * traceSum F.spectrum x) := by
  have p := (complex_of_formula Z a).2
  rw [real_complexTrace Z.energy_converges,h,mul_sub,sub_eq_add_neg,← neg_mul,
    subtractive_correction] at p
  exact p

variable (eq : separatedFormula F) (Z : ZeroCount F)
    (w : WideLaw W F.spectrum) (f : ForestLaw W F.spectrum)
    (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))

include eq Z w f u o

theorem complex_cycle (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum) :
    ComplexFormula W X F := complex_of_formula Z (cycle eq Z w f X u o I d)

theorem complex_cycle_by_cone (A : Corollary65 F) (k : SlotLaw W F.spectrum) :
    ComplexFormula W X F := complex_of_formula Z (cycle_by_cone eq Z w f X u o A k)

end RingPaper
