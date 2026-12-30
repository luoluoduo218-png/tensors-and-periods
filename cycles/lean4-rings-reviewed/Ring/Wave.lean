import Ring.Isolate
/-! §8. Translate the actual closing profile and compute every term at
the two ordinates. Neither summability nor a simple-zero hypothesis is
needed here. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open Matrix
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}


def waveWord (n : ℕ) (p : Signed G) (s : ℝ) : Edge n → Signed G :=
  fun i => if i = close n then shift s p else p

omit [Group G] [Fintype G] in
theorem wave_effective {p : Signed G} (h : ∀ g t, 0 ≤ (p g).val t)
    (s : ℝ) (i : Edge n) (g : G) (t : ℝ) : 0 ≤ (waveWord n p s i g).val t := by
  unfold waveWord
  split
  · exact shift_nonneg s p h g t
  · exact h g t

theorem wave_path (D : Spectrum G Ω) (p : Signed G) (s : ℝ) (z : Ω) :
    D.fourier (path (waveWord n p s)) z = (D.fourier p z)^(n+2) := by
  simp only [fourier_path,waveWord,close,Fin.castSucc_ne_last,if_false,
    List.ofFn_const,List.prod_replicate]

theorem wave_term (D : Spectrum G Ω) (p : Signed G) (s : ℝ) (z : Ω) :
    complexTerm D (waveWord n p s) z =
      ((Complex.exp (Complex.I * ((D.freq z : ℂ) * s)) • D.fourier p z)ᴴ *
        (D.fourier p z)^(n+2)).trace := by
  rw [complexTerm,path_trace,wave_path,show waveWord n p s (close n) = shift s p by
    simp [waveWord],fourier_shift]

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

namespace Isolate
variable {j : J} {ω : ℝ} {p : Signed (Gal K)}
  (h : Source F j ω p)
include h

theorem wave_costs (s : ℝ) :
    costs F.spectrum (waveWord n p s) = fun _ => (F.mult j ω:ℝ) := by
  funext i
  unfold costs waveWord
  split <;> simp [quadratic_shift,energy h]

theorem wave_trace (s : ℝ) :
    traceSum F.spectrum (waveWord n p s) = 2 * (F.mult j ω:ℝ) * Real.cos (ω*s) := by
  change (∑' z, (complexTerm F.spectrum (waveWord n p s) z).re) = _
  refine (evaluate h _ _ ?_ ?_).tsum_eq
  · intro z r y
    rw [wave_term,h.onPair z r y,one_pow,mul_one,conjTranspose_smul,conjTranspose_one,
      trace_smul,trace_one,Fintype.card_fin,at_dimension h z r,Nat.cast_one,smul_eq_mul,
      mul_one,Complex.star_def,Complex.conj_re,mul_comm Complex.I,← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    change Real.cos (z.2.1 * s) = _
    rcases y with y|y <;> simp [y]
  · intro z r
    rw [wave_term,h.quiet z r,smul_zero,conjTranspose_zero,zero_mul,trace_zero,Complex.zero_re]

end Isolate
end RingPaper
