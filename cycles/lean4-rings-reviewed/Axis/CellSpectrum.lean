import Axis.CellField

/-! Absolute convergence for the actual integral matrices and their
real trace contraction. Occurrences count each analytic multiplicity. -/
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

variable (X : Divisor n (level K))

def traceTerm (F : Models.Continuation U) (z : F.Occurrence) :=
  (List.ofFn (fun i : Edge n =>
    if i = 0 then Matrix.conjTranspose (Paper.transform F.spectrum (rim X i.rev) z)
    else Paper.transform F.spectrum (rim X i.rev) z)).prod.trace.re

theorem trace_absolute (Z : ZeroCount F) :
    Summable (fun z => ‖traceTerm X F z‖) ∧
    HasSum (traceTerm X F) (traceSum F.spectrum (rim X)) := by
  have a := Z.trace_converges (rim X)
  constructor
  · simpa only [traceTerm,Paper.transform_eq] using a
  · unfold traceTerm
    simpa only [Paper.transform_eq,traceSum] using a.of_norm.hasSum

theorem cost_sum (Z : ZeroCount F) (e : Label n) :
    HasSum (fun z => (1:ℝ)/2 * ATG.Spectral.hs (Paper.transform F.spectrum (X.profile e) z)^2)
      (Paper.cost F.spectrum (X.profile e)) := by
  simp only [Paper.cost,Paper.transform_eq]
  exact ((Z.energy_converges _).hasSum).mul_left _

theorem energy_support (Z : ZeroCount F) (e : Label n) :
    key e ∈ graph X F.spectrum ↔ 0 < Paper.cost F.spectrum (X.profile e) := by
  classical
  have t : 0 ≤ Paper.cost F.spectrum (X.profile e) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
  rw [lt_iff_le_and_ne,and_iff_right t,ne_comm,Ne,field_null Z]
  simp [graph,mem_image,key_injective.eq_iff,Paper.transform_eq]

theorem triangle_support (X : Divisor 0 (level K)) (F : Models.Continuation U) :
    circle X F.spectrum := by
  rintro ((i|j)|e) d
  · exact (d i rfl).elim
  · exact Fin.elim0 j
  · have := e.property
    have a := e.val.1.isLt
    have b := e.val.2.isLt
    omega

end RimEuler.Cells
