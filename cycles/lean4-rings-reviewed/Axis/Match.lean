import Axis.Difference
import Pad.Euler

/-! Identification with the earlier oriented-edge encoding. Zero
packets are removed only from the list of edges, never from w. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

theorem term_eq (w a : Edge n → ℝ) (M : Finset (Edge n)) :
    term (prev n) w 0 0 (fun i _ => a i) M (fun _ => false) =
      piece w a univ M := by
  have p : univ.filter (fun e => e ∈ M) = M := by ext; simp
  have q : univ.filter (fun i => i ∉ vertices M) = univ \ vertices M := by ext; simp
  unfold term piece
  have ep : (∏ e ∈ M, -a e) = ∏ e, if e ∈ M then -a e else 1 := by
    rw [← prod_filter,p]
  have eq : (∏ i ∈ univ \ vertices M, w i) = ∏ i, if i ∉ vertices M then w i else 1 := by
    rw [← prod_filter,q]
  rw [ep,eq,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases u : i ∈ M <;> by_cases v : prev n i ∈ M <;>
    simp only [used,u,v,or_true,true_or,or_false,false_or,not_false_eq_true,not_true_eq_false,
      if_false,if_true,Bool.false_eq_true,one_mul,mul_one,add_zero]

theorem poly_model (w a : Edge n → ℝ) (E : Finset (Edge n)) (z : ∀ e ∉ E, a e = 0) :
    polynomial w a univ E =
      model (prev n) w 0 0 (fun i _ => a i) (fun _ => false) := by
  unfold polynomial model
  rw [induced_all]
  simp_rw [term_eq]
  refine sum_subset (fun _ h => (choice_iff.mp h).1) ?_
  intro M hM not_in
  have miss : ¬ M ⊆ E := fun h => not_in (choice_iff.mpr ⟨hM,h⟩)
  obtain ⟨e,he,he'⟩ := not_subset.mp miss
  rw [piece,prod_eq_zero he (by rw [z e he',neg_zero]),zero_mul]

open ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] [Fintype G]
    (D : Spectrum G Ω) (x : Edge n → Signed G)

def support : Finset (Edge n) := by
  classical
  exact univ.filter fun e => D.fourier (x e) ≠ 0

theorem live (e : Edge n) : e ∈ support D x ↔ D.fourier (x e) ≠ 0 := by
  classical
  simp [support]

def energy (e : Edge n) := quadratic D (x e)

theorem written (w : Edge n → ℝ) :
    polynomial w (energy D x) univ (support D x) = Quantitative.intrinsic D w x := by
  apply poly_model
  intro e he
  have h : D.fourier (x e) = 0 := by simpa [live] using he
  simp [energy,quadratic,h,ATG.Spectral.hs]


end RimEuler
