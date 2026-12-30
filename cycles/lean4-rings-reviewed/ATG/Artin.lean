import ATG.Real
import ATG.Cap
import ATG.Counting
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Vol. I int:zero-level. Finite-dimensional unitary models, completed
Euler factors, a meromorphic continuation interface, and the actual
analytic order as the multiplicity of each critical-line ordinate. -/
set_option autoImplicit false
noncomputable section
open NumberField Finset Filter Topology
open scoped NumberField Classical
namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] action invariant
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  {J : Type} [Fintype J]

def chosenPrime (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q : Nat.Primes) :
    fiber K q.val := by
  apply Classical.choice
  by_contra h
  haveI := not_nonempty_iff.mp h
  have e := sum_local (K:=K) q.property
  rw [Finset.univ_eq_empty,Finset.sum_empty] at e
  exact (Module.finrank_pos (R:=ℚ) (M:=K)).ne e

/-- Orthogonality and the sum-of-squares condition are recorded explicitly. -/
structure Models (K J : Type) [Field K] [NumberField K] [Fintype J] where
  dim : J → ℕ
  pos : ∀ j, 0 < dim j
  rep : ∀ j, Gal K →* Spectral.Mat (dim j)
  adj : ∀ j g, rep j g⁻¹ = Matrix.conjTranspose (rep j g)
  orth : ∀ i j, ∑ g : Gal K, (rep i g).trace * star (rep j g).trace =
    if i = j then (Fintype.card (Gal K) : ℂ) else 0
  complete : ∑ j, (dim j)^2 = Fintype.card (Gal K)

namespace Models
variable (U : Models K J)

def avg (j : J) (q : Nat.Primes) :=
  (Nat.card (inertia (chosenPrime K q)):ℂ)⁻¹ •
    ∑ a : inertia (chosenPrime K q), U.rep j a.val

def factor (j : J) (z : ℂ) (q : Nat.Primes) :=
  (Matrix.det (1 - ((q.val:ℂ) ^ (-z)) •
    (U.avg j q * U.rep j (frob (chosenPrime K q)))))⁻¹

def lower (q : Nat.Primes) (m : ℕ) (g : Gal K) :=
  ∀ x : 𝓞 K, g • x - x ∈ (chosenPrime K q).val ^ (m+1)

def localExponent (j : J) (q : Nat.Primes) (m : ℕ) := by
  classical
  exact (∑ g ∈ univ.filter (lower (K:=K) q m),
    ((U.dim j:ℝ) - (U.rep j g).trace.re)) / (Nat.card (inertia (chosenPrime K q)) : ℝ)

def conductorTerm (j : J) (q : Nat.Primes) :=
  Real.log (q.val:ℝ) * ∑' m, U.localExponent j q m

def logN (j : J) := ∑' q, U.conductorTerm j q

def parityDim (j : J) (sign : ℂ) :=
  Module.finrank ℂ (LinearMap.ker
    ((U.rep j (conjugation (Classical.arbitrary (InfinitePlace K)))).toLin' -
      sign • LinearMap.id))

def arch (j : J) (z : ℂ) :=
  Complex.exp (z/2 * U.logN j) * (Complex.Gammaℝ z) ^ U.parityDim j 1 *
    (Complex.Gammaℝ (z+1)) ^ U.parityDim j (-1)

def crit (u : ℝ) : ℂ := ⟨1/2,u⟩

/-- Analytic continuation and the critical-line assertion are inputs.
The product, gamma factors, and lower-numbering conductor in its
normalization are fixed before the continuation is supplied. -/
structure Continuation (U : Models K J) where
  Λ : J → ℂ → ℂ
  euler : ∀ j z, 1 < z.re → ∃ l, HasProd (U.factor j z) l ∧ Λ j z = U.arch j z * l
  extend : ∀ j z, MeromorphicAt (Λ j) z
  regular : ∀ j z, z ≠ 0 → z ≠ 1 → AnalyticAt ℂ (Λ j) z
  nonzero : ∀ j u, ¬ ∀ᶠ z in nhds (crit u), Λ j z = 0
  onLine : ∀ j z, z ≠ 0 → z ≠ 1 → Λ j z = 0 → z.re = 1/2

namespace Continuation
variable {U} (F : Continuation U)

theorem line (j : J) (u : ℝ) : AnalyticAt ℂ (F.Λ j) (crit u) := by
  apply F.regular <;> intro e <;> have p := congrArg Complex.re e <;> norm_num [crit] at p

theorem finiteOrder (j : J) (u : ℝ) : (F.line j u).order ≠ ⊤ :=
  fun h => F.nonzero j u ((F.line j u).order_eq_top_iff.mp h)

def mult (j : J) (u : ℝ) := (F.line j u).order.toNat

theorem zero_iff (j : J) (u : ℝ) : 0 < F.mult j u ↔ F.Λ j (crit u) = 0 := by
  simp [mult,Nat.pos_iff_ne_zero,ENat.toNat_eq_zero,F.finiteOrder,
    (F.line j u).order_eq_zero_iff]

abbrev Occurrence := Σ j : J, Σ u : ℝ, Fin (F.mult j u)

theorem vanishes (p : F.Occurrence) : F.Λ p.1 (crit p.2.1) = 0 :=
  (F.zero_iff _ _).mp (Nat.zero_lt_of_lt p.2.2.isLt)

theorem covers (j : J) (z : ℂ) (a : z ≠ 0) (b : z ≠ 1) (h : F.Λ j z = 0) :
    ∃ p : F.Occurrence, p.1 = j ∧ crit p.2.1 = z := by
  have e : crit z.im = z := Complex.ext (F.onLine j z a b h).symm rfl
  exact ⟨⟨j,z.im,⟨0,(F.zero_iff j _).mpr (e.symm ▸ h)⟩⟩,rfl,e⟩

def spectrum : Spectrum (Gal K) F.Occurrence where
  dim p := U.dim p.1
  freq p := p.2.1
  rep p := U.rep p.1
  adj p := U.adj p.1

end Continuation
end Models
end ATG.Cycle.Fine.Fields
