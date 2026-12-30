import ATG.Guards
import ATG.Spectral
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false
noncomputable section
open Finset Filter Topology
namespace ATG.Cycle

theorem predecessor (n : ℕ) : SingleCycle (finRotate (n+1)).symm := by
  intro i j
  have iter (k : ℕ) : ((finRotate (n+1)).symm^[k]) i = i - (k : Fin (n+1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [sub_sub]
  refine ⟨(i-j).val, ?_⟩
  rw [iter]
  simp

variable {S V Ω : Type} [AddCommGroup S] [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Edge (n : ℕ) := Fin (n+3)

def matchingValue (n : ℕ) (D : Spectral.Family V Ω) (w : Edge n → ℝ) (v : Edge n → V) : ℝ :=
  model (finRotate (n+3)).symm w 0 0
    (fun i _ => (∑' z, Spectral.hs (D.A z (v i)) ^ 2) / 2) (fun _ => false)

/-- Number of edges = n+3. n=0 is the triangle, n=1 the square. -/
theorem cycle_formula {n : ℕ} {P : S →+ V} {C : (Edge n → S) → ℝ}
    (W : WidthData P C) (D : Spectral.Family V Ω) (scale : ℝ)
    (normal : ∀ w v, W.model w v = scale * matchingValue n D w v)
    (adm : Edge n → S → Prop)
    (pad : ∀ i (s : S), ∃ d : ℕ → S, (∀ k, adm i (d k)) ∧
      Tendsto (fun k => P (d k)) atTop (𝓝 (P s)))
    (width : (Edge n → S) → Edge n → ℝ)
    (localTests : ∀ x d : Edge n → S, (∀ i, adm i (d i)) →
      Separated (finRotate (n+3)).symm (fun u => W.chi (width u) u)
        (fun u => W.model (width u) (packet P u)) x d (scale * D.series (n+1) (packet P d)))
    (w : Edge n → ℝ) (x : Edge n → S) :
    W.chi w x = scale * (matchingValue n D w (packet P x) -
      ∑' z, (List.ofFn (fun i : Edge n =>
        if i = 0 then Matrix.conjTranspose (D.A z (P (x i.rev)))
        else D.A z (P (x i.rev)))).prod.trace.re) := by
  have ht : Continuous (scale • D.series (n+1)) := (D.continuous (n+1)).const_smul scale
  rw [euler (predecessor (n+2)) W (scale • D.series (n+1)) ht adm pad width localTests,
    normal, mul_sub]
  simp only [MultilinearMap.smul_apply,smul_eq_mul]
  change _ - scale * (∑' z, Spectral.term (n+1) (D.A z) (packet P x)) = _
  simp_rw [Spectral.term_apply]
  rfl

end ATG.Cycle
