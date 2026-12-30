import Phase.Pencil

/-! An explicit real polynomial for §7.2, including its degree and a
description of its complex zeros with no simplicity assumption. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine RimEuler
namespace RingPaper.Phase
variable {n : ℕ}

open Polynomial
variable (E : Edge n → ℝ) (T : ℝ) (w v : Edge n → ℝ) (s : ℝ)

def spectrum : Edge n → ℝ :=
  (normalized_hermitian v _ (hermitian w E (angle E T))).eigenvalues

def poly : ℝ[X] :=
  C (s * ∏ i, v i) * ∏ i, (X + C (spectrum E T w v i))

theorem poly_eval (t : ℝ) :
    (poly E T w v s).eval t = s * (∏ i, v i) * ∏ i, (spectrum E T w v i + t) := by
  simp only [poly,eval_mul,eval_C,eval_prod,eval_add,eval_X,add_comm t]

theorem poly_aeval (z : ℂ) :
    aeval z (poly E T w v s) = ((s * ∏ i, v i : ℝ) : ℂ) *
      ∏ i, ((spectrum E T w v i : ℂ) + z) := by
  simp only [poly,map_mul,map_prod,map_add,aeval_X,aeval_C,Complex.ofReal_mul,Complex.ofReal_prod,add_comm z]
  rfl

theorem complex_line (hv : ∀ i, 0 < v i) (z : ℂ) :
    aeval z (poly E T w v s) =
      (s:ℂ) * (mat w E (angle E T) + z • H v).det := by
  rw [poly_aeval,det_factor v _ (hermitian w E (angle E T)) hv,Complex.ofReal_mul,mul_assoc]
  rfl

theorem poly_eq (hE : ∀ i, 0 ≤ E i) (hT : |T| ≤ 2*Real.sqrt (∏ i, E i))
    (hv : ∀ i, 0 < v i) (t : ℝ) :
    (poly E T w v s).eval t = s * (m (fun i => w i + t * v i) E - T) := by
  apply Complex.ofReal_inj.mp
  rw [poly_eval,Complex.ofReal_mul]
  have e : ((∏ i, (spectrum E T w v i + t) : ℝ) : ℂ) =
      ∏ i, ((spectrum E T w v i : ℂ) + t) := by
    simp only [Complex.ofReal_prod,Complex.ofReal_add]
  rw [e,← poly_aeval,complex_line E T w v s hv,
    ← translate,det_angle E T hE hT,Complex.ofReal_mul]

theorem scalar_pos (hv : ∀ i, 0 < v i) (hs : 0 < s) :
    0 < s * ∏ i, v i :=
  mul_pos hs (prod_pos (fun i _ => hv i))

theorem poly_degree (hv : ∀ i, 0 < v i) (hs : 0 < s) :
    (poly E T w v s).natDegree = n+3 := by
  rw [poly,natDegree_C_mul (scalar_pos v s hv hs).ne',
    natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C (spectrum E T w v i))]
  simp only [natDegree_X_add_C,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem roots_iff (hv : ∀ i, 0 < v i) (hs : 0 < s) (z : ℂ) :
    aeval z (poly E T w v s) = 0 ↔ ∃ i, z = -(spectrum E T w v i : ℂ) := by
  rw [poly_aeval,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr (scalar_pos v s hv hs).ne'),
    prod_eq_zero_iff]
  simp only [mem_univ,true_and]
  exact exists_congr (fun i => by rw [add_comm,eq_neg_iff_add_eq_zero])

theorem roots_real (hv : ∀ i, 0 < v i) (hs : 0 < s) (z : ℂ)
    (hz : aeval z (poly E T w v s) = 0) : z.im = 0 := by
  obtain ⟨i,rfl⟩ := (roots_iff E T w v s hv hs z).mp hz
  simp

theorem real_roots (hE : ∀ i, 0 ≤ E i) (hT : |T| ≤ 2*Real.sqrt (∏ i, E i))
    (hv : ∀ i, 0 < v i) (hs : 0 < s) :
    ∃ p : ℝ[X], p.natDegree = n+3 ∧
      (∀ t : ℝ, p.eval t = s * (m (fun i => w i + t * v i) E - T)) ∧
      (∀ z : ℂ, aeval z p = 0 → z.im = 0) :=
  ⟨poly E T w v s,poly_degree E T w v s hv hs,
    poly_eq E T w v s hE hT hv,roots_real E T w v s hv hs⟩

theorem all_aroots (hE : ∀ i, 0 ≤ E i) (hT : |T| ≤ 2*Real.sqrt (∏ i, E i))
    (hv : ∀ i, 0 < v i) (hs : 0 < s) (p : ℝ[X])
    (u : ∀ t : ℝ, p.eval t = s * (m (fun i => w i + t * v i) E - T)) :
    p.natDegree = n+3 ∧ ∀ z ∈ p.aroots ℂ, z.im = 0 := by
  have e : p = poly E T w v s :=
    Polynomial.funext fun t => (u t).trans (poly_eq E T w v s hE hT hv t).symm
  subst p
  exact ⟨poly_degree E T w v s hv hs,fun z hz =>
    roots_real E T w v s hv hs z (mem_aroots.mp hz).2⟩

end RingPaper.Phase
