import ATG.Decomposition

/-! For a single active source in an orbit the cap removes the entire
equal-time wild increment. Only nonnegativity is needed here. -/
set_option autoImplicit false
noncomputable section
open Real Finset NumberField
namespace ATG.Cycle.Fine
variable {S G : Type} [Group G] [AddCommGroup S]
namespace OrbitData
variable (O : OrbitData G)

omit [Group G] in
theorem capped (nn : ∀ x i j, 0 ≤ O.extra x i j) (x : ℝ) (k j : O.Z) :
    min (O.coeffAt x k) (O.charge x k j) = min (O.coeffAt x k) (O.coeffAt x j) := by
  classical
  by_cases e : j = k
  · subst j; simp [charge]
  rw [charge,if_neg e]
  by_cases d : O.shift k = O.shift j
  · have r : O.radius x k = O.radius x j := by simp [radius,d]
    rw [if_pos d,r,min_self]
    have l := mul_le_mul_of_nonneg_left (min_le_right (exp x) (O.radius x j)) O.nn
    simp only [coeffAt,r,min_self]
    exact min_eq_left (l.trans (le_add_of_nonneg_right (nn x k j)))
  rw [if_neg d,add_zero,coeffAt,coeffAt,← mul_min_of_nonneg _ _ O.nn,
    ← mul_min_of_nonneg _ _ O.nn]
  congr 1
  simp only [min_assoc,min_left_comm,min_comm,min_self]
  rw [← min_assoc (O.radius x k) (O.radius x k),min_self,← min_assoc (exp x) (exp x),min_self]

theorem both_orders (nn : ∀ x i j, 0 ≤ O.extra x i j)
    (A : Seam S G) (c a : S) (x : ℝ) (g : G) (k : O.Z) (o : Bool) :
    O.test A c a x g k o = A.val a x g * O.coeffAt x k +
      ∑ j, O.wt A c x g j * min (O.coeffAt x k) (O.coeffAt x j) := by
  cases o <;> simp [test,O.capped nn]

end OrbitData
namespace Fields
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {M : ℝ} (r : Primes M) (v : fiber K r.val.val)

theorem wild_nn (x : ℝ) (g : Gal K) : 0 ≤ wild v x g := by
  have p : 0 ≤ log (r.val.val:ℝ) := log_nonneg (by exact_mod_cast r.property.one_le)
  unfold wild
  positivity

theorem coefficient : ((prime v).orbit r).coeff = log (r.val.val:ℝ) /
    (Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (rational r.val.val) v.val:ℝ) := by
  classical
  rw [← order_inertia v,Nat.card_eq_fintype_card]
  rfl

theorem finite_cost (A : Seam S (Gal K)) (c a : S) (x : ℝ)
    (g : Gal K) (k : ((prime v).orbit r).Z) (o : Bool) :
    let O := (prime v).orbit r
    O.test A c a x g k o = A.val a x g * O.coeffAt x k +
      ∑ j, O.wt A c x g j * min (O.coeffAt x k) (O.coeffAt x j) :=
  ((prime v).orbit r).both_orders (fun _ _ _ => wild_nn r v _ _) A c a x g k o
end Fields
end ATG.Cycle.Fine
