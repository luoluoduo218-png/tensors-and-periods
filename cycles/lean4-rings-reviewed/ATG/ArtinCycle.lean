import ATG.Completion

/-! Main statements on a fixed totally imaginary Galois field. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset Filter Topology MeasureTheory
namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] discrete atoms
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {J : Type} [Fintype J] {n : ℕ} {U : Models K J} {F : Models.Continuation U}

structure ZeroCount (F : Models.Continuation U) where
  C : ℝ
  nn : 0 ≤ C
  window : ∀ v : ℝ, ∀ s : Finset F.Occurrence, (∀ p ∈ s, |p.2.1 - v| ≤ 1) →
    ∑ p ∈ s, (U.dim p.1:ℝ) ≤ C * (1 + Real.log (2+|v|))

namespace ZeroCount
variable (Z : ZeroCount F)

def count : Count F.spectrum where
  H := ∑ j, (U.dim j:ℝ)
  W := Z.C
  hn := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  wn := Z.nn
  dim p := single_le_sum (f:=fun j => (U.dim j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ p.1)
  windows := Z.window

abbrev space (k : ℕ) := Z.count.control (k+1) (by omega)

include Z

theorem energy_converges (a : Signed (Gal K)) :
    Summable (fun z => Spectral.hs (F.spectrum.fourier a z)^2) := by
  let B := Z.space 0
  exact summable_of_sum_le (fun _ => sq_nonneg _) (B.square (B.P a))

theorem trace_converges (x : Edge n → Signed (Gal K)) :
    Summable (fun z => ‖(List.ofFn (fun i : Edge n =>
      if i = 0 then Matrix.conjTranspose (F.spectrum.fourier (x i.rev) z)
      else F.spectrum.fourier (x i.rev) z)).prod.trace.re‖) := by
  let B := Z.space 0
  have h := B.family.absolute (n:=n+1) (packet B.P x)
  simp_rw [Spectral.term_apply] at h
  exact h

end ZeroCount

def matching {Ω : Type} (D : Spectrum (Gal K) Ω) (w : Edge n → ℝ)
    (x : Edge n → Signed (Gal K)) :=
  model (prev n) w 0 0 (fun i _ => quadratic D (x i)) (fun _ => false)

theorem two_profiles (Z : ZeroCount F) (E : Models.Analysis U F)
    (a c : Signed (Gal K)) (M : ℝ) (ha : Cut a) (hc : Cut c)
    (wa : window (seam (Gal K)) a 1 M) (wc : window (seam (Gal K)) c (-M) (-1)) :
    (∫ y, ((level K).places M).potential (seam (Gal K)) c y ∂ambient (seam (Gal K)) a) =
      (seam (Gal K)).μ a * (seam (Gal K)).ν c + (seam (Gal K)).ν a * (seam (Gal K)).μ c -
        (quadratic F.spectrum (a+c) - quadratic F.spectrum a - quadratic F.spectrum c) := by
  refine ((embedded (functions_spec (Gal K)) ha).integral_map _).trans ?_
  exact polarized_formula (Z.space 0) E.limit c M hc wc a ha wa

/-- The cycle has n+3 edges. X may have arbitrary signed unary
coordinates at every displayed place. Only the auxiliary chords vanish. -/
theorem artin_cycle (Z : ZeroCount F) (A : Models.Analysis U F) (k : ℕ)
    (T : Padding (Z.space k)) (R : Complexes n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (E : Deletion R (Z.space k) s)
    (rules : CohomologyLaws E T (arch_total (K:=K)))
    (M : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At M)) (hc : X.chord = 0) :
    R.euler ((level K).atBand M X) =
      s * (matching F.spectrum (fullWidth (level K) M X) X.rim - traceSum F.spectrum X.rim) := by
  rw [E.widths M X hc]
  exact ring_formula (Z.space k) T R hs E rules A.limit _ _

end ATG.Cycle.Fine.Fields
