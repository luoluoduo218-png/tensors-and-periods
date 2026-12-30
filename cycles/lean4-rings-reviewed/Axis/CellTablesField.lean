import Axis.CellField
import Axis.CellTables

/-! Number-field common-table and mass statements, with no prime
condition on the caller. The finite-place fibres in Fields are empty away from primes. -/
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

theorem tables {I : Type} [Fintype I] (B : I → Pole (level K)) :
    ∃ m₀ : ℝ, ∀ m ≥ m₀, ∀ i,
      fromTable (level K) m (entries (B i) m) = pinPart (B i) ∧
      B i = fromTable (level K) m (entries (B i) m) + anchor (B i) ∧
      mass (B i) = Paper.mass (level K) m (entries (B i) m) + mass (anchor (B i)) :=
  simultaneous (fun _ v => (above (K:=K) v).1) B

/-- An increment from a possibly different table, measured independently
of the table of the original divisor. -/
theorem different_tables {W : Diagram n (level K)} (d : EffectiveLaw W F.spectrum)
    (m l : ℝ) (x : Div n (level K) m) (b : Outside n (Gal K))
    (u : RimOnly F.spectrum x b) (i : Edge n) (P : (level K).At l → ℝ) :
    HasSum (fun j => termAt W (increase (embedTable x b) i (fromTable (level K) l P)) j -
      AllPairs.term (base W) x b j) (lambda W * Paper.mass (level K) l P *
        AllPairs.matching F.spectrum x b (univ.erase i)) := by
  have t : circle (embedTable x b) F.spectrum := by
    unfold circle
    rwa [parts_table]
  have g := equation_four d _ t i (fromTable (level K) l P)
  rwa [term_table,from_mass,poly_table] at g

end RimEuler.Cells
