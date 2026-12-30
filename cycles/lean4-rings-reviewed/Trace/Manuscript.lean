import Trace.Cycle
import Trace.Route
import Ring.Main

/-! Equations (2) and (3) for any listing of the old axes.
Original is the upstream guard theorem on the indicated place diagram,
before the ring argument. The other diagram laws are transported. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber
attribute [local instance] discrete atoms
variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] {L : Level G}
variable (X : Divisor n L)

def edges := oriented (walk σ X)

variable [Fintype G]

def correction (D : Spectrum G Ω) :=
  polar D (path (edges σ X)) (edges σ X (close n))

variable {D : Spectrum G Ω}

theorem correction_trace (h : SquareSummable D) :
    correction σ X D = traceSum D (rim (relabel σ X)) := by
  rw [rim_relabel,correction,edges,trace_polar D h]

theorem correction_rotate (h : SquareSummable D) (k : Edge n) :
    correction (rotateBy σ k) X D = correction σ X D := by
  rw [correction_trace _ _ h,correction_trace _ _ h,trace_rotate]

theorem correction_reflect (h : SquareSummable D) :
    correction (reflect σ) X D = correction σ X D := by
  rw [correction_trace _ _ h,correction_trace _ _ h,trace_reflect]

theorem correction_identity (D : Spectrum G Ω) :
    correction (Equiv.refl _) X D = polar D (path (rim X)) (rim X (close n)) := by
  rw [correction,edges,← walk_identity,oriented_twice]

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {W : Cells.Diagram n (level K)} {X : Divisor n (level K)}

/-- The old complex, all widths and the old matching polynomial remain
on the left and in the polynomial part. Only the correction reads the walk. -/
def OrderedManuscript (W : Cells.Diagram n (level K)) (X : Divisor n (level K))
    (F : Models.Continuation U) (l : ℝ) : Prop :=
  HasSum (termAt W X) (l * (poly X F.spectrum univ - correction σ X F.spectrum)) ∧
  correction σ X F.spectrum = (complexTrace F.spectrum (edges σ X)).re ∧
  Summable (fun z => ‖complexTerm F.spectrum (edges σ X) z‖) ∧
  (∑' z, ‖complexTerm F.spectrum (edges σ X) z‖) ≤ ∏ i, packetNorm F.spectrum (edges σ X i) ∧
  |correction σ X F.spectrum| ≤ ∏ i, packetNorm F.spectrum (edges σ X i)

theorem transport {l : ℝ}
    (h : Manuscript (Renumber.pull σ.symm W) (relabel σ X) F l) :
    OrderedManuscript σ W X F l := by
  unfold Manuscript at h
  rw [pull_identity,poly_full,onZeros_eq,T,rim_relabel] at h
  exact h

theorem read_order {l : ℝ} (Z : ZeroCount F)
    (h : HasSum (termAt W X) (l * (poly X F.spectrum univ - correction σ X F.spectrum))) :
    OrderedManuscript σ W X F l := by
  have a : SquareSummable F.spectrum := Z.energy_converges
  have e : correction σ X F.spectrum = traceSum F.spectrum (edges σ X) := by
    rw [correction,trace_polar _ a]
  refine ⟨h,e.trans (real_complexTrace a _).symm,complex_absolute a _,absolute_bound a _,?_⟩
  rw [e]
  exact trace_bound a _

theorem rotate_order {l : ℝ} (Z : ZeroCount F)
    (h : OrderedManuscript σ W X F l) (k : Edge n) :
    OrderedManuscript (rotateBy σ k) W X F l := by
  apply read_order _ Z
  rw [correction_rotate _ _ Z.energy_converges]
  exact h.1

theorem reflect_order {l : ℝ} (Z : ZeroCount F)
    (h : OrderedManuscript σ W X F l) :
    OrderedManuscript (reflect σ) W X F l := by
  apply read_order _ Z
  rw [correction_reflect _ _ Z.energy_converges]
  exact h.1

/-- This is input from the source on the requested cut chart.
No cyclic identity or Euler answer is included. -/
abbrev CutInput (W : Cells.Diagram n (level K)) (X : Divisor n (level K)) :=
  Original (restrict (base (Renumber.pull σ.symm W)) (other (relabel σ X))).diagram
    (functions_spec (Gal K))

variable (Z : ZeroCount F) (e : separatedFormula F)
    (w : WideLaw W F.spectrum) (f : ForestLaw W F.spectrum)
    (X : Divisor n (level K)) (u : OnCycle σ X F.spectrum)
    (o : CutInput σ W X)

include Z e w f u o

theorem cycle_in_order (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum) :
    OrderedManuscript σ W X F (lambda W) := by
  apply transport
  rw [← pull_lambda σ.symm W]
  exact equation_two Z e (pull_wide _ w) (pull_forest _ f) _ ((on_iff σ X _).mp u) o
    I (pull_effective _ d)

theorem cycle_in_order_by_cone (A : Corollary65 F) (k : SlotLaw W F.spectrum) :
    OrderedManuscript σ W X F (lambda W) := by
  apply transport
  rw [← pull_lambda σ.symm W]
  exact equation_two_by_cone Z e (pull_wide _ w) (pull_forest _ f) _ ((on_iff σ X _).mp u) o
    A (pull_slots _ k)

theorem arithmetic_in_order (A : Corollary65 F) (k : SlotLaw W F.spectrum) (m : UnitObject W) :
    OrderedManuscript σ W X F 1 := by
  rw [← normalized W m]
  exact cycle_in_order_by_cone σ Z e w f X u o A k

theorem old_chi (I : Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum) :
    chi W X = lambda W * (poly X F.spectrum univ - correction σ X F.spectrum) :=
  (sums W X).unique (cycle_in_order σ Z e w f X u o I d).1

end RingPaper.Renumber
