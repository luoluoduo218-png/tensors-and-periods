import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Coordinate version of "Integral bond dimensions on a triangle", §§1–2.
The third local matrix is completely arbitrary. All sums are over the entire
finite bond spaces, including for mixed tensor powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Matrix Finset
namespace ATG.Triangle

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Pair (n : ℕ) := Word n × Word n
variable {n : ℕ}

def flip (x : Word n) : Word n := fun r => !(x r)
def hit (x y z : Word n) : ℕ :=
  ∑ r, if x r = y r ∧ y r = z r then 1 else 0
def agree (x y : Word n) : ℕ := ∑ r, if x r = y r then 1 else 0

theorem count (x y z : Word n) :
    agree x y + agree y z + agree z x = n + 2 * hit x y z := by
  have e : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  unfold agree hit
  conv_rhs => lhs; rw [← e]
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> cases z i <;> decide

@[simp] theorem hit_flip (x y : Word n) : hit x y (flip x) = 0 := by
  apply sum_eq_zero
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [flip, hx, hy]

@[simp] theorem hit_flip_mid (x y : Word n) : hit x (flip x) y = 0 := by
  apply sum_eq_zero
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [flip, hx, hy]

theorem size (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word, Fintype.card_fun]

variable {R Q : Type} [CommRing R] [Fintype Q]

def target (t : R) (x y z : Pair n) : R :=
  if x.2 = y.1 then
    if z = (y.2,x.1) then t^(2*hit x.1 x.2 y.2) else 0
  else 0

theorem minorA (t : R) (x w : Pair n) :
    target t x (w.2, flip w.1) (flip w.1, w.1) = (1 : Matrix (Pair n) (Pair n) R) x w := by
  by_cases h : x.1 = w.1
  · by_cases k : x.2 = w.2
    · rw [Prod.ext h k]; simp [target]
    · have ne : x ≠ w := fun e => k (congrArg Prod.snd e)
      simp [target, k, one_apply, ne]
  · have ne : x ≠ w := fun e => h (congrArg Prod.fst e)
    simp [target, Ne.symm h, one_apply, ne]

@[simp] theorem hit_flip_left (x y : Word n) : hit (flip x) x y = 0 := by
  apply sum_eq_zero
  intro i _
  cases hx : x i <;> simp [flip, hx]

theorem minorB (t : R) (y w : Pair n) :
    target t (flip w.1, w.1) y (w.2,flip w.1) = (1 : Matrix (Pair n) (Pair n) R) y w := by
  by_cases h : y.1 = w.1 <;> by_cases k : y.2 = w.2 <;>
    simp [one_apply, target, Prod.ext_iff, h, k, eq_comm]

theorem minorC (t : R) (z w : Pair n) :
    target t (w.2,flip w.2) (flip w.2,w.1) z = (1 : Matrix (Pair n) (Pair n) R) z w := by
  simp [target, one_apply]

def pairMap (A : Matrix (Pair n) (Word n × Q) R)
    (B : Matrix (Pair n) (Q × Word n) R) (x y : Pair n) (r : Pair n) : R :=
  ∑ l, A x (r.1,l) * B y (l,r.2)

def Realizes (t : R) (A : Matrix (Pair n) (Word n × Q) R)
    (B : Matrix (Pair n) (Q × Word n) R) (C : Matrix (Pair n) (Pair n) R) : Prop :=
  ∀ x y, C *ᵥ pairMap A B x y = target t x y

def Possible (n : ℕ) (t : R) (q : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Fintype.card Q = q)
    (A : Matrix (Pair n) (Word n × Q) R)
    (B : Matrix (Pair n) (Q × Word n) R) (C : Matrix (Pair n) (Pair n) R),
      Realizes t A B C

theorem upperAll (n : ℕ) (t : R) : Possible n t ((2^n)^2) := by
  refine ⟨Pair n, inferInstance, ?_, of (fun x r =>
      if r.1 = x.1 then (if r.2 = (x.2,x.1) then 1 else 0) else 0),
    of (fun y r => if r.2 = y.2 then (if r.1.1 = y.1 then
      t^(2 * hit r.1.2 y.1 y.2) else 0) else 0),
    of (fun z r => if r = (z.2,z.1) then 1 else 0), ?_⟩
  · rw [Fintype.card_prod, size, pow_two]
  intro x y
  funext z
  simp only [mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, pairMap]
  rcases x with ⟨i,j⟩
  rcases y with ⟨r,k⟩
  rcases z with ⟨l,m⟩
  by_cases h : j = r <;> by_cases a : l = k <;> by_cases b : m = i <;>
    simp [h, a, b, target, ite_mul, mul_ite, ite_and, Prod.ext_iff,
      Fintype.sum_prod_type]

theorem upperUnit (n : ℕ) {t : R} (ht : IsUnit t) : Possible n t (2^n) := by
  obtain ⟨u, rfl⟩ := ht
  let t : R := ↑u
  let s : R := ↑(u⁻¹)
  have coeff (i j k : Word n) :
      t^agree k i * ((s^n * t^agree i j) * t^agree j k) = t^(2*hit i j k) := by
    calc
      _ = s^n * t^(agree i j + agree j k + agree k i) := by simp only [pow_add]; ring
      _ = _ := by
        rw [count, pow_add, ← mul_assoc, ← mul_pow]
        simp [s, t]
  refine ⟨Word n, inferInstance, size n,
    of (fun x r => if r = x then s^n * t^agree x.1 x.2 else 0),
    of (fun y r => if r = y then t^agree y.1 y.2 else 0),
    of (fun z r => if r = (z.2,z.1) then t^agree z.1 z.2 else 0), ?_⟩
  intro x y
  funext z
  simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, pairMap]
  rcases x with ⟨i,j⟩
  rcases y with ⟨r,k⟩
  rcases z with ⟨l,m⟩
  by_cases h : j = r <;> by_cases a : l = k <;> by_cases b : m = i <;>
    simp_all [Prod.ext_iff, target, ite_mul, mul_ite, and_iff_left_iff_imp, t]


section Lower
variable {K : Type} [Field K] {t : K}
  {A : Matrix (Pair n) (Word n × Q) K}
  {B : Matrix (Pair n) (Q × Word n) K}
  {C : Matrix (Pair n) (Pair n) K}

theorem factor_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (U : Matrix X Y K) (V : Matrix Y X K) (h : IsUnit (U * V)) :
    Fintype.card X ≤ Fintype.card Y := by
  rw [← rank_of_isUnit _ h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem basic_bound (h : Realizes t A B C) : 2^n ≤ Fintype.card Q := by
  let V : Matrix (Word n × Q) (Pair n) K := of fun r w =>
    ∑ b, C (flip w.1,w.1) (r.1,b) * B (w.2,flip w.1) (r.2,b)
  have eq : A * V = 1 := by
    ext x w
    rw [← minorA t x w, ← h x (w.2, flip w.1)]
    simp only [Matrix.mul_apply, mulVec, dotProduct, V, of_apply, pairMap,
      Fintype.sum_prod_type, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro l _
    ring
  have b := factor_bound A V (by rw [eq]; exact isUnit_one)
  rw [Fintype.card_prod, Fintype.card_prod, size] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

theorem expose (h : Realizes t A B C) :
    ∃ D : Matrix (Pair n) (Pair n) K, C * D = 1 ∧
    ∀ x y, pairMap A B x y = D *ᵥ target t x y := by
  let D : Matrix (Pair n) (Pair n) K := of fun r w =>
    pairMap A B (w.2,flip w.2) (flip w.2,w.1) r
  have eq : C * D = 1 := by
    ext z w
    rw [← minorC t z w, ← h (w.2,flip w.2) (flip w.2,w.1)]
    rfl
  refine ⟨D, eq, ?_⟩
  intro x y
  rw [← h, mulVec_mulVec, Matrix.mul_eq_one_comm.mp eq, one_mulVec]

/-- No choice of a total ordering is necessary. Off the diagonal, any
nonzero entry must strictly increase the weight. -/
theorem nonsingular {X : Type} [Fintype X] [DecidableEq X]
    (M : Matrix X X K) (wt : X → ℕ) (diag : ∀ x, M x x ≠ 0)
    (strict : ∀ x y, M x y ≠ 0 → x ≠ y → wt x < wt y) : IsUnit M := by
  classical
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_apply,
    Finset.sum_eq_single (1 : Equiv.Perm X)]
  · simpa using Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => diag i)
  · intro σ _ hσ
    have hz : ∃ i, M (σ i) i = 0 := by
      by_contra! nz
      have mv : ∃ i, σ i ≠ i := by
        by_contra! all
        exact hσ (Equiv.ext all)
      obtain ⟨i, hi⟩ := mv
      have lt : ∑ j, wt (σ j) < ∑ j, wt j := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : σ j = j
          · exact le_of_eq (congrArg wt hj)
          · exact (strict _ _ (nz j) hj).le
        · exact ⟨i,mem_univ _,strict _ _ (nz i) hi⟩
      exact lt.ne (Equiv.sum_comp σ wt)
    obtain ⟨i,hi⟩ := hz
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi, smul_zero]
  · simp

theorem agrees_lt (i j k : Word n) (e : hit i j (flip k) = 0) (ne : i ≠ k) :
    agree i j < agree k j := by
  have no (r : Fin n) : ¬ (i r = j r ∧ j r = !(k r)) := by
    intro h
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun r => if i r = j r ∧ j r = flip k r then 1 else (0 : ℕ))
      (by intros; exact Nat.zero_le _)).mp e r (mem_univ r)
    simp [flip, h] at hr
  have diff : ∃ r, i r ≠ k r := by
    by_contra! hh
    exact ne (funext hh)
  obtain ⟨s, hs⟩ := diff
  apply Finset.sum_lt_sum
  · intro r _
    specialize no r
    cases hi : i r <;> cases hj : j r <;> cases hk : k r <;> simp_all
  · refine ⟨s, mem_univ _, ?_⟩
    specialize no s
    cases hi : i s <;> cases hj : j s <;> cases hk : k s <;> simp_all

theorem zero_bound (h : Realizes (0 : K) A B C) : (2^n)^2 ≤ Fintype.card Q := by
  classical
  obtain ⟨D,hD,opened⟩ := expose h
  have choice (x : Pair n) : ∃ r, D r (flip x.1,x.1) ≠ 0 := by
    by_contra! hv
    have eq := congrArg (fun M : Matrix (Pair n) (Pair n) K =>
      M (flip x.1,x.1) (flip x.1,x.1)) hD
    simp [Matrix.mul_apply, hv] at eq
  choose r hr using choice
  let U : Matrix (Pair n) Q K := of fun x l => A x ((r x).1,l)
  let V : Matrix Q (Pair n) K := of fun l y => B (y.2,flip y.1) (l,(r y).2)
  have formula (x y : Pair n) :
      (U * V) x y = (D *ᵥ target (0 : K) x (y.2,flip y.1)) ((r x).1,(r y).2) := by
    rw [← opened]; rfl
  have diag (x : Pair n) : (U * V) x x ≠ 0 := by
    rw [formula]
    simpa [mulVec, dotProduct, target, mul_ite] using hr x
  have strict (x y : Pair n) (nz : (U * V) x y ≠ 0) (ne : x ≠ y) :
      agree x.1 x.2 < agree y.1 y.2 := by
    rw [formula] at nz
    have hj : x.2 = y.2 := by
      by_contra hne
      simp [target, hne, mulVec, dotProduct] at nz
    have he : hit x.1 x.2 (flip y.1) = 0 := by
      by_contra hne
      simp [target, mulVec, dotProduct, zero_pow (Nat.mul_ne_zero (by decide : 2 ≠ 0) hne)] at nz
    rw [← hj]
    exact agrees_lt _ _ _ he (fun hi => ne (Prod.ext hi hj))
  have b := factor_bound U V (nonsingular _ (fun x => agree x.1 x.2) diag strict)
  rwa [Fintype.card_prod, size, ← pow_two] at b
end Lower

theorem transport {S : Type} [CommRing S] (φ : R →+* S)
    {t : R} {q : ℕ} (h : Possible n t q) : Possible n (φ t) q := by
  obtain ⟨Q,inst,card,A,B,C,h⟩ := h
  refine ⟨Q,inst,card,A.map φ,B.map φ,C.map φ,?_⟩
  intro x y
  funext z
  have e := congrArg φ (congrFun (h x y) z)
  simpa [Matrix.map_apply, mulVec, dotProduct, pairMap, target, apply_ite, map_sum] using e

theorem optimal [Nontrivial R] (n : ℕ) (t : R) [Decidable (IsUnit t)] :
    IsLeast {q | Possible n t q} (if IsUnit t then 2^n else (2^n)^2) := by
  classical
  constructor
  · split_ifs with ht
    · exact upperUnit n ht
    · exact upperAll n t
  intro q hq
  change Possible n t q at hq
  split_ifs with ht
  · obtain ⟨I,hI⟩ := Ideal.exists_maximal R
    letI := Ideal.Quotient.field I
    obtain ⟨Q,inst,hc,A,B,C,h⟩ := transport (Ideal.Quotient.mk I) hq
    rw [← hc]
    exact basic_bound h
  · obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal (Ideal.span ({t} : Set R))
      (mt Ideal.span_singleton_eq_top.mp ht)
    letI := Ideal.Quotient.field I
    have hz : Ideal.Quotient.mk I t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span (by simp)))
    have h := transport (Ideal.Quotient.mk I) hq
    rw [hz] at h
    obtain ⟨Q,inst,hc,A,B,C,h⟩ := h
    rw [← hc]
    exact zero_bound h

end ATG.Triangle
