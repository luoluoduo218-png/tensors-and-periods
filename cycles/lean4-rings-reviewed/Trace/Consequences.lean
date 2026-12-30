import Trace.Frame
import Ring.Consequences

/-! Consequences in an arbitrary order of the original axes. The
cohomology, changes of pole and pencil are transported term by term. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber
attribute [local instance] discrete atoms
variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}

theorem relabel_pencil (X : Divisor n L) (v : Edge n → ℝ) (t : ℝ) :
    relabel σ (Phase.poleLine X v t) = Phase.poleLine (relabel σ X) (v ∘ σ) t := rfl

theorem pull_pencil (W : Cells.Diagram n L) (X : Divisor n L) (v : Edge n → ℝ) (t : ℝ) :
    termAt (Renumber.pull σ.symm W) (Phase.poleLine (relabel σ X) (v ∘ σ) t) =
    termAt W (Phase.poleLine X v t) := by
  rw [← relabel_pencil,pull_identity]

theorem ordered_widths [MeasurableSpace G] [MeasurableSingletonClass G] (X : Divisor n L) :
    widthsOf (relabel σ X) = widthsOf X ∘ σ := funext (widths_relabel σ X)

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {W : Cells.Diagram n (level K)} {X : Divisor n (level K)}
    {V : Cells.Diagram 1 (level K)}

theorem triangle_in_order (τ : Equiv.Perm (Edge 0)) {X : Divisor 0 (level K)}
    {R : Cells.Diagram 0 (level K)}
    (a : FrameInput (Renumber.pull τ.symm R) F (other (relabel τ X))) :
    let w := widthsOf X ∘ τ
    let x := edges τ X
    let E := costs F.spectrum x
    chi R X = lambda R * (w 0 * w 1 * w 2 - E 0 * w 2 - E 1 * w 0 - E 2 * w 1 -
      polar F.spectrum (conv (x 0) (x 1)) (x 2)) := by
  have h := triangle_expansion (Y := relabel τ X) a
  simp only [ordered_widths,rim_relabel,pull_chi,relabel_inv,pull_lambda] at h
  exact h

theorem square_in_order (τ : Equiv.Perm (Edge 1)) {Y : Divisor 1 (level K)}
    (a : FrameInput (Renumber.pull τ.symm V) F (other (relabel τ Y)))
    (u : OnCycle τ Y F.spectrum) (m : UnitObject V) :
    let w := widthsOf Y ∘ τ
    let x := edges τ Y
    let E := costs F.spectrum x
    chi V Y =
      w 0 * w 1 * w 2 * w 3 - E 0 * w 2 * w 3 - E 1 * w 0 * w 3 -
      E 2 * w 0 * w 1 - E 3 * w 1 * w 2 + E 0 * E 2 + E 1 * E 3 -
      polar F.spectrum (conv (conv (x 0) (x 1)) (x 2)) (x 3) ∧
    correction τ Y F.spectrum =
      polar F.spectrum (conv (x 0) (x 1)) (conv (x 3) (flip (x 2))) := by
  have h := equation_one a ((on_iff τ Y _).mp u) (pull_unit _ m)
  simp only [ordered_widths,T,rim_relabel,pull_chi,relabel_inv] at h
  exact h

variable (a : FrameInput (Renumber.pull σ.symm W) F (other (relabel σ X)))
  (u : OnCycle σ X F.spectrum) (a₄ : FrameInput V F 0) (h₄ : 0 < lambda V)
include a u a₄ h₄

theorem determinant_in_order :
    let E := costs F.spectrum (edges σ X)
    (chi W X : ℂ) = (lambda W : ℂ) *
      (Phase.mat (widthsOf X ∘ σ) E (Phase.angle E (correction σ X F.spectrum))).det := by
  have h := determinant a ((on_iff σ X _).mp u) a₄ h₄
  simp only [ordered_widths,T,rim_relabel,pull_chi,relabel_inv,pull_lambda] at h
  exact h

theorem roots_in_order (v : Edge n → ℝ) (hv : ∀ i, 0 < v i) (hs : 0 < lambda W) :
    ∃ p : Polynomial ℝ, p.natDegree = n+3 ∧
      (∀ t : ℝ, HasSum (termAt W (Phase.poleLine X v t)) (p.eval t)) ∧
      (∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) := by
  obtain ⟨p,d,t,r⟩ := real_roots a ((on_iff σ X _).mp u) a₄ h₄ (v ∘ σ)
    (fun i => hv _) (by rwa [pull_lambda])
  refine ⟨p,d,fun s => ?_,r⟩
  rw [← pull_pencil σ]
  exact t s

end RingPaper.Renumber
