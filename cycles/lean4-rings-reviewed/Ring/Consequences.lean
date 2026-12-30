import Phase
import Ring.Degrees
import Ring.Main
/-! §1 and §7.2, assembled without supplying an Euler identity or trace
bound as arguments. -/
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

variable {W : Diagram n (level K)} {V : Diagram 1 (level K)}
    {X : Divisor n (level K)}

theorem FrameInput.cycle (a : FrameInput W F (other X)) (u : circle X F.spectrum) :
    Formula W X F :=
  Cells.cycle a.formula a.count (subset_wide a.inertia) a.forest X u a.guards
    a.interpolation a.deletion

theorem equation_one {Y : Divisor 1 (level K)} (a : FrameInput V F (other Y))
    (u : circle Y F.spectrum) (m : UnitObject V) :
    let w := widthsOf Y
    let x := rim Y
    let E := costs F.spectrum x
    chi V Y =
      w 0 * w 1 * w 2 * w 3 - E 0 * w 2 * w 3 - E 1 * w 0 * w 3 -
      E 2 * w 0 * w 1 - E 3 * w 1 * w 2 + E 0 * E 2 + E 1 * E 3 -
      polar F.spectrum (conv (conv (x 0) (x 1)) (x 2)) (x 3) ∧
    T Y F = polar F.spectrum (conv (x 0) (x 1)) (conv (x 3) (flip (x 2))) := by
  intro w x E
  constructor
  · rw [a.value u,normalized _ m,one_mul,square,trace_polar _ a.count.energy_converges]
    rfl
  · rw [trace_eq a.count,two_paths a.count.energy_converges]

theorem triangle_expansion {R : Diagram 0 (level K)} {Y : Divisor 0 (level K)}
    (a : FrameInput R F (other Y)) :
    let w := widthsOf Y
    let x := rim Y
    let E := costs F.spectrum x
    chi R Y = lambda R * (w 0 * w 1 * w 2 - E 0 * w 2 - E 1 * w 0 - E 2 * w 1 -
      polar F.spectrum (conv (x 0) (x 1)) (x 2)) := by
  intro w x E
  rw [a.value (triangle_support Y F),triangle,trace_polar _ a.count.energy_converges]
  rfl

variable (a : FrameInput W F (other X)) (u : circle X F.spectrum)
  (a₄ : FrameInput V F 0) (h₄ : 0 < lambda V)
include a u a₄ h₄

theorem determinant :
    (chi W X : ℂ) = (lambda W : ℂ) *
      (Phase.mat (widthsOf X) (costs F.spectrum (rim X))
        (Phase.angle (costs F.spectrum (rim X)) (T X F))).det := by
  rw [trace_eq a.count]
  exact Phase.euler_det X u (a.cycle u) (formula13 a₄ h₄ _)

theorem real_roots (v : Edge n → ℝ) (hv : ∀ i, 0 < v i) (hs : 0 < lambda W) :
    ∃ p : Polynomial ℝ, p.natDegree = n+3 ∧
      (∀ t : ℝ, HasSum (termAt W (Phase.poleLine X v t)) (p.eval t)) ∧
      (∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) :=
  Phase.euler_roots X a.deletion u (a.cycle u) (formula13 a₄ h₄ _) v hv hs

end RingPaper
