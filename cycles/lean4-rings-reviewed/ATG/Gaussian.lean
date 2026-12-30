import ATG.Fields
import Mathlib.NumberTheory.Cyclotomic.Rat

/-! A closed arithmetic example, the fourth cyclotomic field ℚ(i). -/
set_option autoImplicit false
noncomputable section
open NumberField
open IsCyclotomicExtension
namespace ATG.Cycle.Fine.Fields.Gaussian
abbrev K := CyclotomicField 4 ℚ
def i : K := zeta 4 ℚ K

theorem square : i ^ 2 = -1 := by
  have r : IsPrimitiveRoot i 4 := zeta_spec 4 ℚ K
  have s : (i ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact r.pow_eq_one
  exact (sq_eq_one_iff.mp s).resolve_left (fun e => (by decide : ¬ 4 ∣ 2)
    (r.dvd_of_pow_eq_one _ e))

instance galois : IsGalois ℚ K := IsCyclotomicExtension.isGalois 4 ℚ K

instance imaginary : IsTotallyComplex K where
  isComplex w := by
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro wr
    have h := RingHom.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal wr) i
    have im : (w.embedding i).im = 0 := Complex.conj_eq_iff_im.mp h
    have s : w.embedding i * w.embedding i = -1 := by
      rw [← map_mul,← sq,square,map_neg,map_one]
    have neg := congrArg Complex.re s
    simp [Complex.mul_re,im] at neg
    nlinarith [sq_nonneg (w.embedding i).re]

theorem degree : Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) K (Polynomial.cyclotomic.irreducible_rat (by decide))]
  change Nat.totient (2^2) = 2
  rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
  norm_num

def model : Level (Gal K) := level K

theorem arch_normalized : ∑ w, model.archWeight w = 1 := arch_total (K := K)

theorem finite_normalized (q : ℕ) (hq : q.Prime) : ∑ v, model.primeWeight q v = 1 :=
  prime_total (K := K) hq

theorem at_two : ∑ v : fiber K 2, localDegree v = 2 :=
  (sum_local Nat.prime_two).trans degree

end ATG.Cycle.Fine.Fields.Gaussian
