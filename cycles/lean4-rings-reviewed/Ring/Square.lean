import Ring.Framework
import Conv.Path
import Trace.Flip

/-! The test square from §7.1. Only matrix multiplication, involution
and the square-summability of the convolution are needed on the spectral side. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open Matrix
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}

def testWord (a b : Signed G) : Edge 1 → Signed G := ![a,b,flip b,a]

theorem fourth_term (D : Spectrum G Ω) (x : Edge 1 → Signed G) (z : Ω) :
    complexTerm D x z =
      ((D.fourier (conv (x 3) (flip (x 2))) z)ᴴ * D.fourier (conv (x 0) (x 1)) z).trace := by
  rw [complexTerm,path_trace,fourier_conv,fourier_flip,conjTranspose_mul,
    conjTranspose_conjTranspose,fourier_path]
  change ((D.fourier (x 3) z)ᴴ * (List.ofFn (fun i : Fin 3 => D.fourier (x i.rev.castSucc) z)).prod).trace = _
  rw [fourier_conv]
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  rfl

theorem fourth_real (D : Spectrum G Ω) (a b : Signed G) (z : Ω) :
    (complexTerm D (testWord a b) z).re = ATG.Spectral.hs (D.fourier (conv a b) z)^2 := by
  rw [fourth_term]
  change ((D.fourier (conv a (flip (flip b))) z)ᴴ * D.fourier (conv a b) z).trace.re = _
  rw [flip_flip,traceSq]

theorem fourth_sum (D : Spectrum G Ω) (a b : Signed G) :
    traceSum D (testWord a b) = 2 * quadratic D (conv a b) := by
  change (∑' z, (complexTerm D (testWord a b) z).re) = _
  simp_rw [fourth_real]
  rw [quadratic]
  ring

theorem fourth_matches (D : Spectrum G Ω) (a b : Signed G) :
    rimPoly 0 (costs D (testWord a b)) = 2 * quadratic D a * quadratic D b := by
  rw [square]
  simp only [Pi.zero_apply,mul_zero,zero_mul,sub_zero,zero_add]
  change quadratic D a * quadratic D (flip b) + quadratic D b * quadratic D a = _
  rw [energy_flip]
  ring

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {V : Diagram 1 (level K)}

theorem square_nonnegative (a : FrameInput V F 0) (p q : Signed (Gal K)) :
    let X := exhibit (level K) (testWord p q) 0
    (∀ j : ℤ, j ≠ 2 → Gone V X j) ∧
    degreeLength V X 2 = lambda V * (2 * (quadratic F.spectrum p * quadratic F.spectrum q -
      quadratic F.spectrum (conv p q))) := by
  intro X
  have c := even_window (X:=X) a.inertia (exhibit_circle _ _ _)
    (exhibit_width (arch_total (K:=K)) _ _) (k:=2) rfl
  refine ⟨c,?_⟩
  have t : chi V X = _ := a.given (testWord p q) 0
  rw [even_collapse c,fourth_sum,fourth_matches] at t
  norm_num at t
  rw [t]
  ring

theorem formula12 (a : FrameInput V F 0) (u : UnitObject V) (p q : Signed (Gal K)) :
    degreeLength V (exhibit (level K) (testWord p q) 0) 2 =
      2 * (quadratic F.spectrum p * quadratic F.spectrum q - quadratic F.spectrum (conv p q)) ∧
    quadratic F.spectrum (conv p q) ≤ quadratic F.spectrum p * quadratic F.spectrum q := by
  have t := (square_nonnegative a p q).2
  rw [normalized V u,one_mul] at t
  exact ⟨t,by have s := degree_nn V (exhibit (level K) (testWord p q) 0) 2; rw [t] at s; linarith⟩

theorem submultiplicative (a : FrameInput V F 0) (u : 0 < lambda V)
    (p q : Signed (Gal K)) :
    quadratic F.spectrum (conv p q) ≤ quadratic F.spectrum p * quadratic F.spectrum q := by
  have s := degree_nn V (exhibit (level K) (testWord p q) 0) 2
  rw [(square_nonnegative a p q).2] at s
  have pos := nonneg_of_mul_nonneg_right s u
  linarith

end RingPaper
