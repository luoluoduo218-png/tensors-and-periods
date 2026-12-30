import ATG.DecayEstimate
import Mathlib.Analysis.PSeries

/-! Vol. I int:count at one fixed Galois level. Group the finite
spectral sums in unit windows before taking any infinite sum. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] {D : Spectrum G Ω}

structure Count (D : Spectrum G Ω) where
  H : ℝ
  W : ℝ
  hn : 0 ≤ H
  wn : 0 ≤ W
  dim : ∀ z, (D.dim z:ℝ) ≤ H
  windows : ∀ v : ℝ, ∀ s : Finset Ω, (∀ z ∈ s, |D.freq z - v| ≤ 1) →
    ∑ z ∈ s, (D.dim z:ℝ) ≤ W * (1 + log (2+|v|))

namespace Count
variable (N : Count D)

def bin (D : Spectrum G Ω) (z : Ω) := ⌊|D.freq z|⌋₊ + 1
theorem interval (z : Ω) {m : ℕ} (h : bin D z = m) :
    |D.freq z| < (m:ℝ) ∧ (m:ℝ) ≤ 1+|D.freq z| := by
  subst m
  simp only [bin,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _, by linarith [Nat.floor_le (abs_nonneg (D.freq z))]⟩

theorem log_bound {x : ℝ} (p : 1 ≤ x) :
    1 + log (2+x) ≤ 7 * x ^ (1/2:ℝ) := by
  have e := Real.log_le_rpow_div (by linarith : 0 ≤ 2+x) (by norm_num : (0:ℝ)<1/2)
  have u := Real.rpow_le_rpow (by linarith : 0 ≤ 2+x) (by linarith : 2+x ≤ 3*x)
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at u
  have t : (3:ℝ) ^ (1/2:ℝ) ≤ 3 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have y := Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/2)
  linarith [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ x ^ (1/2:ℝ))]

theorem count_bin (s : Finset Ω) {m : ℕ} (pm : 1 ≤ (m:ℝ))
    (h : ∀ z ∈ s, bin D z = m) :
    ∑ z ∈ s, (D.dim z:ℝ) ≤ 14*N.W*(m:ℝ)^(1/2:ℝ) := by
  have a := N.windows m (s.filter (fun z => 0 ≤ D.freq z)) (by
    intro z hz
    obtain ⟨e,g⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := interval z (h _ e)
    rw [abs_of_nonneg g] at l r
    rw [abs_le]; constructor <;> linarith)
  have b := N.windows (-m) (s.filter (fun z => ¬0 ≤ D.freq z)) (by
    intro z hz
    obtain ⟨e,g⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := interval z (h _ e)
    rw [abs_of_neg (not_le.mp g)] at l r
    rw [abs_le]; constructor <;> linarith)
  rw [abs_neg] at b
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at a b
  rw [← sum_filter_add_sum_filter_not s (fun z => 0 ≤ D.freq z)]
  linarith [mul_le_mul_of_nonneg_left (log_bound pm) N.wn]

def weight (D : Spectrum G Ω) (z : Ω) := ((D.dim z:ℝ)/(1+|D.freq z|))^2
def cost (m : ℕ) := 14*N.H*N.W * (1 / ((m:ℝ) ^ (3/2:ℝ)))

theorem cost_nn (m : ℕ) : 0 ≤ N.cost m := by
  have := N.wn
  have := N.hn
  unfold cost
  positivity

theorem majorant (s : Finset Ω) {m : ℕ} (pm : 1 ≤ (m:ℝ))
    (h : ∀ z ∈ s, bin D z = m) :
    ∑ z ∈ s, weight D z ≤ N.cost m := by
  have p : 0 < (m:ℝ) := by linarith
  calc
    _ ≤ ∑ z ∈ s, N.H * (D.dim z:ℝ) / (m:ℝ)^2 := by
      apply sum_le_sum
      intro z hz
      unfold weight
      rw [div_pow]
      apply div_le_div₀
      · exact mul_nonneg N.hn (Nat.cast_nonneg _)
      · rw [sq]
        exact mul_le_mul_of_nonneg_right (N.dim z) (Nat.cast_nonneg _)
      · positivity
      · exact pow_le_pow_left₀ p.le (interval z (h z hz)).2 _
    _ ≤ N.H * (14*N.W*(m:ℝ)^(1/2:ℝ)) / (m:ℝ)^2 := by
      rw [← sum_div,← mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (N.count_bin s pm h) N.hn) (sq_nonneg _)
    _ = _ := by
      have t : (m:ℝ) ^ (1/2:ℝ) * (m:ℝ) ^ (3/2:ℝ) = (m:ℝ)^2 := by
        rw [← Real.rpow_add p,show (1/2:ℝ)+3/2 = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      unfold cost
      field_simp
      linear_combination 14*N.H*N.W*t

theorem cost_sum : Summable N.cost :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left _

theorem total (s : Finset Ω) : ∑ z ∈ s, weight D z ≤ ∑' m, N.cost m := by
  rw [← sum_fiberwise_of_maps_to (t:=s.image (bin D)) (g:=bin D)
    (fun z hz => mem_image_of_mem _ hz)]
  refine (sum_le_sum ?_).trans (N.cost_sum.sum_le_tsum _ (fun i _ => N.cost_nn i))
  intro m hm
  obtain ⟨z,_,rfl⟩ := mem_image.mp hm
  exact N.majorant _ (by simp [bin]) (fun _ hx => (mem_filter.mp hx).2)

variable [Fintype G]
theorem block {a : Signed G} {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (h : Jet k a r) (z : Ω) :
    Spectral.hs (D.fourier a z)^2 ≤ weight D z * (2*totalTail*r)^2 := by
  let b := (2*totalTail*r)/(1+|D.freq z|)
  rw [Spectral.square]
  calc
    _ ≤ ∑ _i : Fin (D.dim z), ∑ _j : Fin (D.dim z), b^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (D.fourier_bound hk h z i j) _
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,weight,b,div_pow]
      ring

def control (k : ℕ) (hk : 1 ≤ k) : Control D where
  k := k
  C := √(∑' m, N.cost m) * (2*totalTail)
  nn := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) tail_nn)
  estimate a r h s := by
    apply (sum_le_sum (fun z (_ : z ∈ s) => block (D:=D) hk h z)).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (N.total s) (sq_nonneg _)).trans
    rw [mul_assoc (√_),mul_pow (√_),Real.sq_sqrt (tsum_nonneg N.cost_nn)]

end Count
end ATG.Cycle.Fine.Analytic
