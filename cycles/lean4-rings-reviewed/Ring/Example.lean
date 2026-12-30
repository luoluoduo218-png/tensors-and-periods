import Ring.Wave
import Ring.Consequences
/-! Exact table and witnesses for the failure of determination by
the energies, even at fixed unary-adjusted widths. -/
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

namespace Isolate

variable {j : J} {ω : ℝ} {p : Signed (Gal K)}
    {W : Diagram n (level K)} (h : Source F j ω p)
    (a : FrameInput W F 0) (m : UnitObject W)

def exampleAt (n : ℕ) (p : Signed (Gal K)) (s : ℝ) :=
  exhibit (level K) (waveWord n p s) 0

theorem zero_width (s : ℝ) : widthsOf (exampleAt n p s) = 0 :=
  exhibit_width (arch_total (K:=K)) _ _

include h a m
theorem example_value (s : ℝ) :
    chi W (exampleAt n p s) =
      rimPoly (n:=n) 0 (fun _ => (F.mult j ω:ℝ)) - 2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  rw [exampleAt,a.given,normalized _ m,one_mul,wave_costs h,wave_trace h]

theorem table_even (s : ℝ) {k : ℕ} (e : n+3 = 2*k) :
    chi W (exampleAt n p s) =
      2 * (-1:ℝ)^k * (F.mult j ω:ℝ)^k - 2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  rw [example_value h a m,uniform_even (by omega),show (n+3)/2 = k by omega]

theorem table_odd (s : ℝ) (e : (n+3)%2 = 1) :
    chi W (exampleAt n p s) = -2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  rw [example_value h a m,odd_zero _ e]
  ring

omit a m in
theorem period_jump :
    traceSum F.spectrum (waveWord n p 0) ≠ traceSum F.spectrum (waveWord n p (Real.pi/ω)) := by
  have b : 0 < (F.mult j ω:ℝ) := by exact_mod_cast mult_pos h
  rw [wave_trace h,wave_trace h,mul_zero,Real.cos_zero,mul_div_cancel₀ _ h.positive.ne',
    Real.cos_pi]
  linarith

theorem distinct :
    let X := exampleAt n p 0
    let Y := exampleAt n p (Real.pi/ω)
    widthsOf X = 0 ∧ widthsOf Y = 0 ∧
    costs F.spectrum (rim X) = costs F.spectrum (rim Y) ∧
    T X F ≠ T Y F ∧ chi W X ≠ chi W Y := by
  intro X Y
  refine ⟨zero_width _,zero_width _,(wave_costs h _).trans (wave_costs h _).symm,?_,?_⟩
  · rw [trace_eq a.count,trace_eq a.count]
    exact period_jump h
  · change chi W (exampleAt n p _) ≠ chi W (exampleAt n p _)
    rw [example_value h a m,example_value h a m]
    intro e
    apply period_jump (n:=n) h
    rw [wave_trace h,wave_trace h]
    exact sub_right_injective e

theorem angle_jump {V : Diagram 1 (level K)} (v : FrameInput V F 0) (hv : 0 < lambda V) :
    let θ := fun X : Divisor n (level K) => Phase.angle (costs F.spectrum (rim X)) (T X F)
    θ (exampleAt n p 0) ≠ θ (exampleAt n p (Real.pi/ω)) := by
  intro θ
  have t := distinct h a m
  intro e
  apply t.2.2.2.2
  apply Complex.ofReal_injective
  have mat (s : ℝ) := determinant (X:=exampleAt n p s) a (exhibit_circle _ _ _) v hv
  rw [mat,mat, t.1,t.2.1]
  unfold θ at e
  rw [e,t.2.2.1]

end Isolate
end RingPaper
