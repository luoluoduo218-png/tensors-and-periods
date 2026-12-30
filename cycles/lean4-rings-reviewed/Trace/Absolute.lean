import ATG.Real

/-! Equation (3). These estimates use the actual packet ℓ² norm. The
first bound is on the *complex* trace, before taking the real part. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix ATG.Spectral ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace RingPaper
variable {G Ω : Type} [Group G] [Fintype G] {n m : ℕ}

def complexTerm (D : Spectrum G Ω) (x : Edge n → Signed G) (z : Ω) : ℂ :=
  (List.ofFn (fun i : Edge n =>
    if i = 0 then (D.fourier (x i.rev) z)ᴴ
    else D.fourier (x i.rev) z)).prod.trace

def complexTrace (D : Spectrum G Ω) (x : Edge n → Signed G) : ℂ :=
  ∑' z, complexTerm D x z

def packetNorm (D : Spectrum G Ω) (a : Signed G) : ℝ :=
  Real.sqrt (∑' z, hs (D.fourier a z)^2)

def SquareSummable (D : Spectrum G Ω) : Prop :=
  ∀ a : Signed G, Summable (fun z => hs (D.fourier a z)^2)

theorem complex_matrix_bound (a : Fin (n+2) → Mat m) :
    ‖(List.ofFn a).prod.trace‖ ≤ ∏ i, hs (a i) := by
  rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
  exact (traceBound _ _).trans <| mul_le_mul_of_nonneg_left (productBound _) (nn _)

theorem complex_term_bound (D : Spectrum G Ω) (x : Edge n → Signed G) (z : Ω) :
    ‖complexTerm D x z‖ ≤ ∏ i, hs (D.fourier (x i) z) := by
  unfold complexTerm
  apply le_trans (complex_matrix_bound _)
  rw [← Equiv.prod_comp Fin.revPerm (fun i => hs (D.fourier (x i) z))]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  split <;> simp [adjoint]

theorem packetNorm_nonneg (D : Spectrum G Ω) (a : Signed G) :
    0 ≤ packetNorm D a := Real.sqrt_nonneg _

theorem packetNorm_square (D : Spectrum G Ω) (a : Signed G) :
    (packetNorm D a)^2 = 2 * quadratic D a := by
  unfold packetNorm quadratic
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  ring

variable {D : Spectrum G Ω} (h : SquareSummable D)
include h

theorem energy_partial (a : Signed G) (s : Finset Ω) :
    ∑ z ∈ s, hs (D.fourier a z)^2 ≤ (packetNorm D a)^2 := by
  rw [packetNorm, Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  exact (h a).sum_le_tsum s fun _ _ => sq_nonneg _

theorem one_packet_bound (a : Signed G) (z : Ω) :
    hs (D.fourier a z) ≤ packetNorm D a :=
  le_of_sq_le_sq (by simpa using energy_partial h a {z}) (packetNorm_nonneg _ _)

theorem complex_partial (x : Edge n → Signed G) (s : Finset Ω) :
    ∑ z ∈ s, ‖complexTerm D x z‖ ≤ ∏ i, packetNorm D (x i) := by
  let i : Edge n := 0
  let j : Edge n := Fin.succ (0 : Fin (n+2))
  let tail := ∏ k : Fin (n+1), packetNorm D (x k.succ.succ)
  have ht : 0 ≤ tail := prod_nonneg fun _ _ => packetNorm_nonneg _ _
  have pair : ∑ z ∈ s, hs (D.fourier (x i) z) * hs (D.fourier (x j) z) ≤
      packetNorm D (x i) * packetNorm D (x j) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (packetNorm_nonneg _ _) (packetNorm_nonneg _ _))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans <| mul_le_mul (energy_partial h _ _)
      (energy_partial h _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right pair ht)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  apply le_trans (complex_term_bound _ _ _)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => nn _) (fun _ _ => one_packet_bound h _ _))
    (mul_nonneg (nn _) (nn _))

theorem complex_absolute (x : Edge n → Signed G) :
    Summable (fun z => ‖complexTerm D x z‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (complex_partial h x)

theorem complex_hasSum (x : Edge n → Signed G) :
    HasSum (complexTerm D x) (complexTrace D x) :=
  (complex_absolute h x).of_norm.hasSum

theorem real_complexTrace (x : Edge n → Signed G) :
    (complexTrace D x).re = traceSum D x :=
  Complex.re_tsum (complex_absolute h x).of_norm

theorem absolute_bound (x : Edge n → Signed G) :
    ∑' z, ‖complexTerm D x z‖ ≤ ∏ i, packetNorm D (x i) :=
  (complex_absolute h x).tsum_le_of_sum_le (complex_partial h x)

theorem complex_bound (x : Edge n → Signed G) :
    ‖complexTrace D x‖ ≤ ∏ i, packetNorm D (x i) :=
  (norm_tsum_le_tsum_norm (complex_absolute h x)).trans (absolute_bound h x)

theorem trace_bound (x : Edge n → Signed G) :
    |traceSum D x| ≤ ∏ i, packetNorm D (x i) := by
  rw [← real_complexTrace h]
  exact (Complex.abs_re_le_norm _).trans (complex_bound h x)

end RingPaper
