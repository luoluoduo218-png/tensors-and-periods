import Ring.Sharp
/-! §7.3. The even case uses the two perfect matchings with their
actual signs. The odd case determines only a difference of lengths. -/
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
  {X : Divisor n (level K)} {k : ℕ}

theorem even_length (a : FrameInput W F (other X)) (u : circle X F.spectrum)
    (z : widthsOf X = 0) (e : n+3 = 2*k) :
    let E := costs F.spectrum (rim X)
    let T := traceSum F.spectrum (rim X)
    (∀ j : ℤ, j ≠ k → Gone W X j) ∧
    degreeLength W X k = lambda W * (altA E + altB E - (-1:ℝ)^k*T) := by
  intro E T
  have c := even_window a.inertia u z e
  refine ⟨c,?_⟩
  have h := a.value u
  rw [z,even_zero _ (by omega),show (n+3)/2 = k by omega,even_collapse c] at h
  have s : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  change (-1:ℝ)^k * degreeLength W X k = lambda W * ((-1:ℝ)^k * (altA E + altB E) - T) at h
  calc
    _ = (-1:ℝ)^k * ((-1:ℝ)^k * degreeLength W X k) := by rw [← mul_assoc,s,one_mul]
    _ = _ := by rw [h,mul_left_comm,mul_sub,← mul_assoc,s,one_mul]

theorem odd_length (a : FrameInput W F (other X)) (u : circle X F.spectrum)
    (z : widthsOf X = 0) (e : n+3 = 2*k+1) :
    (∀ j : ℤ, j ≠ k → j ≠ (k:ℤ)+1 → Gone W X j) ∧
    chi W X = -lambda W * traceSum F.spectrum (rim X) ∧
    (-1:ℝ)^k * (degreeLength W X k - degreeLength W X ((k:ℤ)+1)) = chi W X := by
  have c := odd_window a.inertia u z e
  refine ⟨c,?_,(odd_collapse c).symm⟩
  rw [a.value u,z,odd_zero _ (by omega)]
  ring

theorem even_estimate (A B T l : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hT : |T| ≤ 2 * Real.sqrt (A*B)) (k : ℕ) :
    l * (Real.sqrt A - Real.sqrt B)^2 ≤ l * (A+B-(-1:ℝ)^k*T) ∧
    l * (A+B-(-1:ℝ)^k*T) ≤ l * (Real.sqrt A + Real.sqrt B)^2 := by
  have t : |(-1:ℝ)^k*T| ≤ 2 * (Real.sqrt A * Real.sqrt B) := by
    rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← Real.sqrt_mul hA]
  constructor <;> apply mul_le_mul_of_nonneg_left _ hl <;>
    nlinarith [(abs_le.mp t).1,(abs_le.mp t).2, Real.sq_sqrt hA,Real.sq_sqrt hB]

theorem even_bounds (a : FrameInput W F (other X)) (u : circle X F.spectrum)
    (z : widthsOf X = 0) (e : n+3 = 2*k)
    (v : FrameInput V F 0) (hv : 0 < lambda V) :
    let E := costs F.spectrum (rim X)
    lambda W * (Real.sqrt (altA E) - Real.sqrt (altB E))^2 ≤ degreeLength W X k ∧
    degreeLength W X k ≤ lambda W * (Real.sqrt (altA E) + Real.sqrt (altB E))^2 := by
  intro E
  rw [(even_length a u z e).2]
  exact even_estimate (altA E) (altB E) _ (lambda W) (prod_nonneg fun _ _ => costs_nn _ _ _)
    (prod_nonneg fun _ _ => costs_nn _ _ _) (W.len.nn _)
    (by rw [times_alt]; exact formula13 v hv _) k

end RingPaper
