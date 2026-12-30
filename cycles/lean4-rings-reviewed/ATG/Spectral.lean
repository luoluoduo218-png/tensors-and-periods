import ATG.Cycles
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Analysis.NormedSpace.Multilinear.Basic

/-! The spectral side. Dimensions may depend on the zero (including its
representation and multiplicity). The product is ordered, with only the
closing edge conjugate-transposed. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ATG.Spectral

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
variable {m n : ℕ}

def hs (A : Mat m) : ℝ := Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

theorem nn (A : Mat m) : 0 ≤ hs A := Real.sqrt_nonneg _
theorem square (A : Mat m) : hs A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem adjoint (A : Mat m) : hs Aᴴ = hs A := by
  simp only [hs,conjTranspose_apply,norm_star]
  rw [sum_comm]

theorem mul (A B : Mat m) : hs (A * B) ≤ hs A * hs B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (nn _) (nn _))
  rw [square, mul_pow, square, square, sum_comm (f := fun i j => ‖B i j‖^2)]
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [Matrix.mul_apply]
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [norm_mul] using norm_sum_le (univ : Finset (Fin m)) (fun k => A i k * B k j)) 2

theorem traceBound (A B : Mat m) : ‖(A * B).trace‖ ≤ hs A * hs B := by
  let f (z : Fin m × Fin m) := ‖A z.1 z.2‖
  let g (z : Fin m × Fin m) := ‖B z.2 z.1‖
  have eq : (A * B).trace = ∑ z : Fin m × Fin m, A z.1 z.2 * B z.2 z.1 :=
    by simp [Matrix.trace,Fintype.sum_prod_type,Matrix.mul_apply]
  rw [eq]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul]
  refine le_of_sq_le_sq ?_ (mul_nonneg (nn _) (nn _))
  rw [mul_pow,square,square,sum_comm (f := fun i j => ‖B i j‖^2)]
  simpa only [Fintype.sum_prod_type,f,g] using sum_mul_sq_le_sq_mul_sq univ f g

theorem productBound (a : Fin (n+1) → Mat m) :
    hs (List.ofFn a).prod ≤ ∏ i, hs (a i) := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact (mul _ _).trans (mul_le_mul_of_nonneg_left (ih _) (nn _))

theorem longTrace (a : Fin (n+2) → Mat m) :
    ‖(List.ofFn a).prod.trace.re‖ ≤ ∏ i, hs (a i) := by
  rw [Real.norm_eq_abs,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
  exact (Complex.abs_re_le_norm _).trans <| (traceBound _ _).trans <|
    mul_le_mul_of_nonneg_left (productBound _) (nn _)

def adj (m : ℕ) : Mat m →ₗ[ℝ] Mat m where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := by intros; simp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def factor (A : V →ₗ[ℝ] Mat m) (i : Fin (n+2)) : V →ₗ[ℝ] Mat m :=
  if i = 0 then (adj m).comp A else A

def term (n : ℕ) (A : V →ₗ[ℝ] Mat m) :
    MultilinearMap ℝ (fun _ : Fin (n+2) => V) ℝ :=
  let t := Complex.reLm.comp (Matrix.traceLinearMap (Fin m) ℝ ℂ)
  let prod := MultilinearMap.mkPiAlgebraFin ℝ (n+2) (Mat m)
  (t.compMultilinearMap (prod.compLinearMap (fun i => factor A i))).domDomCongr Fin.revPerm

theorem term_apply (A : V →ₗ[ℝ] Mat m) (v : Fin (n+2) → V) :
    term n A v =
    (List.ofFn (fun i : Fin (n+2) =>
      if i = 0 then (A (v i.rev))ᴴ else A (v i.rev))).prod.trace.re := by
  change (List.ofFn (fun i : Fin (n+2) => factor A i (v i.rev))).prod.trace.re = _
  simp [factor,ite_apply,adj]

theorem termBound (A : V →ₗ[ℝ] Mat m) (v : Fin (n+2) → V) :
    ‖term n A v‖ ≤ ∏ i, hs (A (v i)) := by
  rw [term_apply]
  apply le_trans (longTrace _)
  rw [← Equiv.prod_comp Fin.revPerm (fun i => hs (A (v i)))]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  split <;> simp [adjoint]


/-- A uniform bound on finite sums of squares. In applications the norm on
V must simultaneously control allowances (e.g. a representative norm). -/
structure Family (V Ω : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  dim : Ω → ℕ
  A : ∀ z, V →ₗ[ℝ] Mat (dim z)
  K : ℝ
  k0 : 0 ≤ K
  energy : ∀ v (s : Finset Ω), ∑ z ∈ s, hs (A z v) ^ 2 ≤ (K * ‖v‖)^2

namespace Family
variable {Ω : Type} (D : Family V Ω)

theorem unitBound (z : Ω) (v : V) : hs (D.A z v) ≤ D.K * ‖v‖ := by
  exact le_of_sq_le_sq (by simpa using D.energy v {z}) (mul_nonneg D.k0 (norm_nonneg _))

theorem finiteBound (v : Fin (n+2) → V) (s : Finset Ω) :
    ∑ z ∈ s, ‖term n (D.A z) v‖ ≤ ∏ i, D.K * ‖v i‖ := by
  let i : Fin (n+2) := 0
  let j : Fin (n+2) := Fin.succ (0 : Fin (n+1))
  let tail : ℝ := ∏ k : Fin n, D.K * ‖v k.succ.succ‖
  have ht : 0 ≤ tail := prod_nonneg fun _ _ => mul_nonneg D.k0 (norm_nonneg _)
  have pair : ∑ z ∈ s, hs (D.A z (v i)) * hs (D.A z (v j)) ≤
      D.K * ‖v i‖ * (D.K * ‖v j‖) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg D.k0 (norm_nonneg _))
      (mul_nonneg D.k0 (norm_nonneg _)))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans <|
      mul_le_mul (D.energy _ _) (D.energy _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right pair ht)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  apply le_trans (termBound _ _)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => nn _) (fun k _ => D.unitBound z (v k.succ.succ)))
    (mul_nonneg (nn _) (nn _))

theorem absolute (v : Fin (n+2) → V) : Summable fun z => ‖term n (D.A z) v‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (D.finiteBound v)

theorem sums (v : Fin (n+2) → V) : Summable fun z => term n (D.A z) v :=
  (D.absolute v).of_norm

def series (n : ℕ) : MultilinearMap ℝ (fun _ : Fin (n+2) => V) ℝ where
  toFun v := ∑' z, term n (D.A z) v
  map_update_add' := by
    intro inst v i x y
    simp_rw [MultilinearMap.map_update_add]
    exact (D.sums _).tsum_add (D.sums _)
  map_update_smul' := by
    intro inst v i c y
    simp_rw [MultilinearMap.map_update_smul, smul_eq_mul]
    exact (D.sums _).tsum_mul_left _

theorem norm_series (v : Fin (n+2) → V) :
    ‖D.series n v‖ ≤ D.K ^ (n+2) * ∏ i, ‖v i‖ := by
  have h := (D.absolute v).tsum_le_of_sum_le (D.finiteBound v)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  exact (norm_tsum_le_tsum_norm (D.absolute v)).trans h

theorem continuous (n : ℕ) : Continuous (D.series n) :=
  (D.series n).continuous_of_bound _ (D.norm_series)

end Family
end ATG.Spectral
