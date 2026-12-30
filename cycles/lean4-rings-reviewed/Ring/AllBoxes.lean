import Ring.Main
/-! A consequence, never used to obtain (2). The bound (11) for a
separated box becomes an equality on every signed box. This also
covers base points with arbitrarily many nonzero silent seams. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

namespace Difference

theorem top {I S V : Type} [Fintype I] [DecidableEq I] [AddCommGroup S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (P : S →+ V)
    (M : MultilinearMap ℝ (fun _ : I => V) ℝ) (x d : I → S) :
    box (fun y => M (packet P y)) x d = M (packet P d) := by
  let g : I → Bool → V := fun i t => sign t • P (if t then x i + d i else x i)
  have e : packet P d = fun i => ∑ t : Bool, g i t := by
    funext i
    simp [g,ATG.Cycle.sign,Fintype.sum_bool,packet]
  rw [e,MultilinearMap.map_sum,box]
  apply sum_congr rfl
  intro b _
  exact (M.map_smul_univ (fun i => sign (b i)) (packet P (vertex x d b))).symm

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}


theorem trace_box (Z : ZeroCount F) (x d : Edge n → Signed (Gal K)) :
    box (traceSum F.spectrum) x d = traceSum F.spectrum d := by
  let B := Z.space 0
  have e : traceSum F.spectrum = fun y : Edge n → Signed (Gal K) =>
      B.family.series (n+1) (packet B.P y) := by
    funext y
    change _ = ∑' z, ATG.Spectral.term (n+1) (B.family.A z) (packet B.P y)
    simp_rw [ATG.Spectral.term_apply]
    rfl
  rw [e]
  exact top B.P (B.family.series (n+1)) x d

variable (X : Divisor n (level K))

def setRim (y : Edge n → Signed (Gal K)) : Divisor n (level K) :=
  ⟨X.pole,Sum.elim (Sum.elim y (fan X)) (other X)⟩

theorem same_outside (u : circle X F.spectrum) (y : Edge n → Signed (Gal K)) :
    circle (setRim X y) F.spectrum := by
  rintro ((i|j)|k) h
  · exact (h i rfl).elim
  · exact u (.inl (.inr j)) h
  · exact u (.inr k) h

variable {W : Diagram n (level K)} (Z : ZeroCount F)
    (e : separatedFormula F) (w : WideLaw W F.spectrum)
    (f : ForestLaw W F.spectrum) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K)))
    (I : Quantitative.Book2283 F.spectrum) (d : EffectiveLaw W F.spectrum)

include Z e w f u o I d

theorem all_boxes (step : Edge n → Signed (Gal K)) :
    box (fun y => Cells.remainder W (setRim X y) F.spectrum) (rim X) step =
      -lambda W * polar F.spectrum (path step) (step (close n)) := by
  have c (y : Edge n → Signed (Gal K)) : Cells.remainder W (setRim X y) F.spectrum =
      -lambda W * traceSum F.spectrum y := by
    have a := equation_two Z e w f (setRim X y) (same_outside X u y) o I d
    rw [Cells.remainder,(sums _ _).unique a.1,trace_eq Z,
      show rim (setRim X y) = y from rfl]
    ring
  rw [← trace_polar _ Z.energy_converges,← trace_box Z (rim X),box,box,mul_sum]
  exact sum_congr rfl fun b _ => by rw [c,mul_left_comm]

end Difference
end RingPaper
