import Ring.Levels
import Trace.Consequences
import Places.Unit
/-! Coherence of change of field, orientation, numbering, and positive
pencils. All comparison statements here are evaluated on the old graphs. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

namespace Renumber

theorem lift_flip {G H : Type} [Group G] [Group H] (π : H →* G) (a : Signed G) :
    liftSigned π (flip a) = flip (liftSigned π a) := by
  funext h
  apply Subtype.ext
  funext t
  simp [liftSigned,flip_apply]

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] [Fintype I] {V : Models E I} {B : Models.Continuation V}
    {π : Gal E →* Gal K}
variable (E) [Algebra K E] (σ : Equiv.Perm (Edge n)) (X : Divisor n (level K))

theorem up_relabel :
    (down K E).inflate (relabel σ X) = relabel σ ((down K E).inflate X) := by
  refine Divisor.ext rfl (funext fun e => ?_)
  simp only [Projection.inflate,relabel,profiles_apply]
  split
  · rfl
  · exact lift_flip _ _

theorem up_pencil (v : Edge n → ℝ) (t : ℝ) :
    (down K E).inflate (Phase.poleLine X v t) =
    Phase.poleLine ((down K E).inflate X) v t := by
  exact Divisor.ext (funext (fun i => PlaceLift.lift_line K E (X.pole i) (t*v i))) rfl

theorem up_twice (P : Type) [Field P] [NumberField P] [IsGalois ℚ P]
    [IsTotallyComplex P] [Algebra E P] [Algebra K P] [IsScalarTower K E P] :
    (down E P).inflate ((down K E).inflate X) = (down K P).inflate X := by
  refine Divisor.ext (funext fun i => LinearMap.congr_fun (PlaceLift.lift_comp K E P) _) ?_
  funext e
  change liftSigned _ (liftSigned _ (X.profile e)) = liftSigned _ _
  rw [lift_comp,PlaceLift.restrict_comp]

variable {E} {W : Diagram n (level K)} {R : Diagram n (level E)}
  (a : FrameInput (Renumber.pull σ.symm W) F (other (relabel σ X)))
  (b : FrameInput (Renumber.pull σ.symm R) B (other (relabel σ ((down K E).inflate X))))
  (u : OnCycle σ X F.spectrum)

include a b u
theorem level_in_order (p : SameWeil (PlaceLift.restrict K E) F.spectrum B.spectrum) :
    let Y := (down K E).inflate X
    OrderedManuscript σ W X F (lambda W) ∧ OrderedManuscript σ R Y B (lambda R) ∧
    OnCycle σ Y B.spectrum ∧ correction σ Y B.spectrum = correction σ X F.spectrum ∧
    lambda W * chi R Y = lambda R * chi W X ∧
    (UnitObject W → UnitObject R → chi R Y = chi W X) := by
  intro Y
  have c : FrameInput (Renumber.pull σ.symm R) B
      (other ((down K E).inflate (relabel σ X))) := (up_relabel E σ X).symm ▸ b
  have l := levels (relabel σ X) a c ((on_iff σ X _).mp u) p
  unfold Compatible at l
  dsimp only at l
  rw [up_relabel] at l
  obtain ⟨_,_,support,t,x,y,h,unit⟩ := l
  simp only [pull_chi,relabel_inv,pull_lambda] at h unit
  rw [pull_lambda] at x y
  rw [T,T,rim_relabel,rim_relabel] at t
  exact ⟨transport σ x,transport σ y,(on_iff σ Y _).mpr support,t,h,
    fun i j => unit (pull_unit _ i) (pull_unit _ j)⟩

end Renumber
end RingPaper
