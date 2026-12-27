import ATG.Counts
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
namespace ATG.Triangle

theorem primeJump (n p : ℕ) (hp : p.Prime) :
    IsLeast {q | Possible n (p : ℚ) q} (2^n) ∧ IsLeast {q | Possible n (p : ℤ) q} (4^n) := by
  classical
  have hq : IsUnit (p : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
  have hz : ¬ IsUnit (p : ℤ) := by simpa [Int.isUnit_iff_natAbs_eq] using hp.ne_one
  refine ⟨by simpa only [if_pos hq] using optimal n (p : ℚ), ?_⟩
  have t := optimal n (p : ℤ)
  rw [if_neg hz,← pow_mul,Nat.mul_comm, pow_mul] at t
  exact t

/-- A witness to the obstruction at the triangle. -/
theorem obstruction : Possible 1 (2 : ℚ) 2 ∧ ¬ Possible 1 (2 : ℤ) 2 := by
  obtain ⟨h₁,h₂⟩ := primeJump 1 2 Nat.prime_two
  constructor
  · simpa using h₁.1
  · intro hz
    have bad : 4^1 ≤ 2 := h₂.2 (by simpa using hz)
    exact (by decide : ¬4^1 ≤ 2) bad

variable {n : ℕ} {R : Type} [CommRing R]
abbrev Side (n : ℕ) := Word n × Fin (n+1)

def Enlarged (n : ℕ) (t : R) (q : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Fintype.card Q = q)
    (A : Matrix (Pair n) (Side n × Q) R)
    (B : Matrix (Pair n) (Q × Side n) R)
    (C : Matrix (Pair n) (Side n × Side n) R),
    ∀ x y z, (∑ a, ∑ b, C z (a,b) * ∑ l, A x (a,l) * B y (l,b)) = target t x y z

theorem enlargedUpper (n : ℕ) (t : R) : Enlarged n t (2^n) := by
  refine ⟨Word n,inferInstance,size n,
    of (fun x u => if u.1 = (x.1,label x.1 x.2) then
      (if u.2 = x.2 then 1 else 0) else 0),
    of (fun y u => if u.2 = (y.2,label y.1 y.2) then
      (if u.1 = y.1 then 1 else 0) else 0),
    of (fun z u => if z = (u.2.1,u.1.1) then
      (if n ≤ u.1.2.val + u.2.2.val + agree u.2.1 u.1.1 then
        t^(u.1.2.val + u.2.2.val + agree u.2.1 u.1.1 - n) else 0) else 0),?_⟩
  intro x y z
  rw [sum_eq_single (x.1,label x.1 x.2)]
  · rw [sum_eq_single (y.2,label y.1 y.2)]
    · by_cases h : x.2 = y.1
      · simp [of_apply,target,ite_mul, h, label, count]
      simp [of_apply,target,ite_mul,h,Ne.symm h]
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

theorem enlargedLower [Nontrivial R] {t : R} {q : ℕ} (h : Enlarged n t q) :
    2^n ≤ (n+1)*q := by
  classical
  obtain ⟨Q,inst,rfl,A,B,C,eq⟩ := h
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  let V : Matrix (Side n × Q) (Pair n) R := of fun r w =>
    ∑ b, C (flip w.1,w.1) (r.1,b) * B (w.2,flip w.1) (r.2,b)
  have one : A * V = 1 := by
    ext x w
    rw [← minorA t x w, ← eq]
    simp only [Matrix.mul_apply,V,of_apply,Fintype.sum_prod_type,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro l _
    ring
  have one' : A.map φ * V.map φ = 1 := by
    ext x w
    simpa [Matrix.mul_apply,Matrix.map_apply,one_apply,apply_ite] using
      congrArg φ (congrArg (fun M : Matrix (Pair n) (Pair n) R => M x w) one)
  have h := factor_bound (A.map φ) (V.map φ) (by rw [one']; exact isUnit_one)
  simp only [Side,Pair,Fintype.card_prod,Fintype.card_fin,size,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem growth [Nontrivial R] (t : R) (q : ℕ → ℕ)
    (least : ∀ n, IsLeast {r | Enlarged n t r} (q n)) :
    Tendsto (fun n => Real.logb 2 (q n) / n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    have h' : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h
    simpa [Real.logb,div_right_comm] using h'.div_const (Real.log 2)
  have bot : Tendsto (fun n : ℕ => 1 - Real.logb 2 ((n:ℝ)+1)/n) atTop (𝓝 1) :=
    by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hlog
  have bounds : ∀ᶠ n : ℕ in atTop, 1 - Real.logb 2 ((n:ℝ)+1) / n ≤ Real.logb 2 (q n) / n ∧
      Real.logb 2 (q n) / n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    have h₁ : (2:ℝ)^n ≤ ((n:ℝ)+1)*q n := by exact_mod_cast enlargedLower (least n).1
    have h₂ : (q n:ℝ) ≤ 2^n := by exact_mod_cast (least n).2 (enlargedUpper n t)
    have hq : (0:ℝ) < q n := pos_of_mul_pos_right ((by positivity : (0:ℝ)<2^n).trans_le h₁)
      (by positivity)
    have b : (1:ℝ) < 2 := by norm_num
    have l := Real.logb_le_logb_of_le b (by positivity) h₁
    have u := Real.logb_le_logb_of_le b hq h₂
    rw [Real.logb_mul (by positivity) hq.ne'] at l
    rw [Real.logb_pow,Real.logb_self_eq_one b,mul_one] at l u
    constructor
    · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ nn]
      linarith
    · rw [div_le_iff₀ nn,one_mul]
      exact u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
end ATG.Triangle
