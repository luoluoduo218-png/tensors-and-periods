import ATG.Level
import Mathlib.RingTheory.Filtration
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius

/-! The finite level of Volume I from a totally imaginary Galois number
field. No enumeration of ideals, choices of Frobenius, or local degrees
are requested as input. -/
set_option autoImplicit false
noncomputable section
open NumberField Ideal Finset
open scoped NumberField
namespace ATG.Cycle.Fine.Fields

abbrev rational (q : ℕ) := Ideal.span ({(q:ℤ)} : Set ℤ)

theorem nonzero {q : ℕ} (hq : q.Prime) : rational q ≠ ⊥ :=
  fun e => (Nat.cast_ne_zero.mpr hq.ne_zero : (q:ℤ) ≠ 0) (span_singleton_eq_bot.mp e)

theorem maximal {q : ℕ} (hq : q.Prime) : (rational q).IsMaximal :=
  ((span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero : (q:ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp hq)).isMaximal (nonzero hq)

variable (K : Type) [Field K] [NumberField K]
abbrev Gal := K ≃ₐ[ℚ] K
def fiber (q : ℕ) : Finset (Ideal (𝓞 K)) :=
  if q.Prime then primesOverFinset (rational q) (𝓞 K) else ∅

variable {K} {q : ℕ}

theorem above (v : fiber K q) :
    q.Prime ∧ v.val.IsPrime ∧ v.val.LiesOver (rational q) := by
  have h := v.property
  by_cases hq : q.Prime
  · haveI := maximal hq
    have z : v.val ∈ (↑(fiber K q) : Set _) := h
    have hs : (↑(fiber K q) : Set _) = primesOver (rational q) (𝓞 K) := by
      rw [fiber,if_pos hq,coe_primesOverFinset (nonzero hq)]
    have z' : v.val ∈ primesOver (rational q) (𝓞 K) := Set.mem_of_mem_of_subset z hs.le
    exact ⟨hq,z'⟩
  simp [fiber,hq] at h

theorem residual (v : fiber K q) : Finite (𝓞 K ⧸ v.val) := by
  haveI := (above v).2.2
  apply v.val.finiteQuotientOfFreeOfNeBot
  intro e
  have w := over_def v.val (rational q)
  apply nonzero (above v).1
  rw [w,e]
  exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))

variable [IsGalois ℚ K]
local instance action : MulSemiringAction (Gal K) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
local instance invariant : Algebra.IsInvariant ℤ (𝓞 K) (Gal K) :=
  Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)

def inertia (v : fiber K q) : Subgroup (Gal K) :=
  v.val.toAddSubgroup.inertia (Gal K)

def frob (v : fiber K q) : Gal K := by
  haveI := (above v).2.1
  haveI := residual v
  exact arithFrobAt ℤ (Gal K) v.val

theorem frob_spec (v : fiber K q) : IsArithFrobAt ℤ (frob v) v.val := by
  haveI := (above v).2.1
  haveI := residual v
  exact IsArithFrobAt.arithFrobAt ℤ (Gal K) v.val

theorem frob_unique (v : fiber K q) (σ : Gal K) (hσ : IsArithFrobAt ℤ σ v.val) :
    σ * (frob v)⁻¹ ∈ inertia v := hσ.mul_inv_mem_inertia (frob_spec v)

variable [IsTotallyComplex K]

theorem conj_exists (w : InfinitePlace K) :
    ∃ σ : Gal K, ComplexEmbedding.IsConj w.embedding σ ∧ σ ≠ 1 := by
  have h : ¬ InfinitePlace.IsUnramified ℚ w :=
    InfinitePlace.not_isUnramified_iff.mpr
      ⟨IsTotallyComplex.isComplex _,IsTotallyReal.isReal _⟩
  rw [← InfinitePlace.mk_embedding w,
    InfinitePlace.isUnramified_mk_iff_forall_isConj] at h
  push_neg at h
  exact h

def conjugation (w : InfinitePlace K) := (conj_exists w).choose

theorem conj_sq (w : InfinitePlace K) : conjugation w * conjugation w = 1 := by
  have c : ComplexEmbedding.IsConj w.embedding (conjugation w) := (conj_exists w).choose_spec.1
  exact (show conjugation w * conjugation w = conjugation w * (conjugation w)⁻¹ from
    congrArg (conjugation w * ·) (c.ext c.symm)).trans (mul_inv_cancel _)

omit [IsTotallyComplex K] in
theorem frob_q (v : fiber K q) (x : 𝓞 K) :
    frob v • x - x ^ q ∈ v.val := by
  haveI := (above v).2.2
  have n : Nat.card (ℤ ⧸ v.val.under ℤ) = q := by
    rw [← over_def v.val (rational q)]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv).trans (Nat.card_zmod q)
  have h := frob_spec v x
  rw [n] at h
  exact h

/-- Lower ramification groups with lower indices i ≥ 1, indexed by i-1.
The upper-numbering interval has length |Gᵢ|/|G₀|. Averaging on Gᵢ
therefore gives weight 1/|G₀| to each of its elements. -/
def jumps (v : fiber K q) (g : Gal K) :=
  {n : ℕ // ∀ x : 𝓞 K, g • x - x ∈ v.val ^ (n+2)}

omit [IsTotallyComplex K] in
theorem finite_jumps (v : fiber K q) (g : Gal K) (ng : g ≠ 1) : Finite (jumps v g) := by
  have existsX : ∃ x : 𝓞 K, g • x - x ≠ 0 := by
    by_contra! h
    apply ng
    apply (galRestrict ℤ ℚ K (𝓞 K)).injective
    rw [map_one]
    exact AlgEquiv.ext (fun x => sub_eq_zero.mp (h x))
  obtain ⟨x,hx⟩ := existsX
  have existsN : ∃ n : ℕ, g • x - x ∉ v.val ^ n := by
    by_contra! h
    have z : g • x - x ∈ ⨅ n : ℕ, v.val ^ n := Ideal.mem_iInf.mpr h
    rw [v.val.iInf_pow_eq_bot_of_isDomain (above v).2.1.ne_top] at z
    exact hx z
  obtain ⟨n,hn⟩ := existsN
  have b (j : jumps v g) : j.val < n := by
    by_contra! h
    exact hn (Ideal.pow_le_pow_right (show n ≤ j.val + 2 by omega) (j.property x))
  exact Finite.of_injective (fun j : jumps v g => (⟨j.val,b j⟩ : Fin n))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

def wild (v : fiber K q) (t : ℝ) (g : Gal K) :=
  Real.log (q : ℝ) * Real.exp t * (Nat.card (jumps v g) : ℝ) / Nat.card (inertia v)

def prime (v : fiber K q) : PrimeChart (Gal K) where
  inertia := inertia v
  frobenius := frob v
  ramification := wild v
  nonneg := by
    intro t g
    have h : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (above v).1.one_le)
    unfold wild
    positivity

def localDegree (v : fiber K q) :=
  ramificationIdx (algebraMap ℤ (𝓞 K)) (rational q) v.val * (rational q).inertiaDeg v.val

def level (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] :
    Level (Gal K) where
  Arch := InfinitePlace K
  conjugation := conjugation
  nontrivial := fun w => (conj_exists w).choose_spec.2
  involution := conj_sq
  atPrime := fun q => ↥(fiber K q)
  data := fun _ => prime
  archWeight := fun w => (w.mult:ℝ) / Module.finrank ℚ K
  archNN := fun _ => by positivity
  primeWeight := fun _ v => (localDegree v:ℝ) / Module.finrank ℚ K
  primeNN := fun _ _ => by positivity

theorem arch_total : ∑ w, (level K).archWeight w = 1 := by
  change (∑ w : InfinitePlace K, (w.mult : ℝ) / Module.finrank ℚ K) = _
  rw [← Finset.sum_div,← Nat.cast_sum,InfinitePlace.sum_mult_eq,div_self]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'

omit [IsTotallyComplex K] in
theorem sum_local (hq : q.Prime) :
    ∑ v : fiber K q, localDegree v = Module.finrank ℚ K := by
  haveI := maximal hq
  have eq (v : fiber K q) : localDegree v =
      (rational q).ramificationIdxIn (𝓞 K) * (rational q).inertiaDegIn (𝓞 K) := by
    haveI := (above v).2.1
    haveI := (above v).2.2
    rw [ramificationIdxIn_eq_ramificationIdx _ v.val ℚ K,inertiaDegIn_eq_inertiaDeg _ v.val ℚ K]
    rfl
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
  have e := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (nonzero hq) (𝓞 K) ℚ K
  rw [← coe_primesOverFinset (nonzero hq),Set.ncard_coe_Finset] at e
  simpa [fiber,hq] using e

theorem prime_total (hq : q.Prime) : ∑ v, (level K).primeWeight q v = 1 := by
  change (∑ v : fiber K q, (localDegree v : ℝ) / Module.finrank ℚ K) = _
  rw [← Finset.sum_div,← Nat.cast_sum,sum_local hq,div_self]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'

end ATG.Cycle.Fine.Fields
