import Conv.NewTypes

/-! Exhaustion by the lifted types.
Character orthogonality computes the squared norm of the weighted sum.
Its value at 1 already accounts for that entire norm, by completeness. -/
set_option autoImplicit false
noncomputable section

open Finset NumberField ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open scoped Classical
namespace RingPaper

variable {K J : Type} [Field K] [NumberField K] [Fintype J] (U : Models K J)

def regular (g : Gal K) : ℂ := ∑ j, (U.dim j:ℂ) * (U.rep j g).trace

theorem regular_one : regular U 1 = Fintype.card (Gal K) := by
  simp only [regular,map_one,Matrix.trace_one,Fintype.card_fin,← sq]
  exact_mod_cast U.complete

theorem regular_pair (j : J) :
    ∑ g, regular U g * star (U.rep j g).trace =
      (U.dim j:ℂ) * Fintype.card (Gal K) := by
  simp only [regular,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,U.orth,mul_ite,mul_zero]
  simp

theorem regular_square :
    ∑ g, regular U g * star (regular U g) =
      (Fintype.card (Gal K):ℂ) * Fintype.card (Gal K) := by
  have e (g : Gal K) : star (regular U g) = ∑ j, star (U.rep j g).trace * (U.dim j:ℂ) := by
    simp only [regular,star_sum,star_mul,star_natCast]
  simp only [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,regular_pair]
  have h (j : J) : (U.dim j:ℂ) * Fintype.card (Gal K) * U.dim j =
      (U.dim j:ℂ)^2 * Fintype.card (Gal K) := by ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  congr 1
  exact_mod_cast U.complete

theorem regular_eq (g : Gal K) :
    regular U g = if g = 1 then (Fintype.card (Gal K) : ℂ) else 0 := by
  by_cases hg : g = 1
  · rw [if_pos hg,hg,regular_one]
  rw [if_neg hg,← Complex.normSq_eq_zero]
  have h := congrArg Complex.re (regular_square U)
  simp only [Complex.re_sum,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  rw [← Finset.sum_erase_add _ _ (mem_univ 1),regular_one,Complex.normSq_natCast] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
    (add_right_cancel (h.trans (zero_add _).symm)) _ (mem_erase.mpr ⟨hg,mem_univ _⟩)

theorem trace_inflation {H G : Type} [Group H] [Group G] (π : H →* G) {m n : ℕ}
    (ρ : G →* ATG.Spectral.Mat m) (σ : H →* ATG.Spectral.Mat n)
    (d : n = m) (r : HEq σ (ρ.comp π)) (h : H) : (σ h).trace = (ρ (π h)).trace := by
  subst n
  rw [eq_of_heq r]
  rfl

variable {E I : Type} [Field E] [NumberField E] [Fintype I] (V : Models E I)
  (π : Gal E →* Gal K) (ι : J ↪ I)
  (hd : ∀ j, V.dim (ι j) = U.dim j)
  (hr : ∀ j, HEq (V.rep (ι j)) ((U.rep j).comp π))

include hd hr in
theorem regular_new_orth (i : I) (hi : i ∉ Set.range ι) :
    ∑ h, regular U (π h) * star (V.rep i h).trace = 0 := by
  have t (j : J) (h : Gal E) : (U.rep j (π h)).trace = (V.rep (ι j) h).trace :=
    (trace_inflation π _ _ (hd j) (hr j) h).symm
  simp only [regular,t,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum,V.orth,if_neg (show ι j ≠ i from fun w => hi ⟨j,w⟩),mul_zero]

theorem regular_old_pos (i : I) (ho : ∀ h, π h = 1 → V.rep i h = 1) :
    0 < (∑ h, regular U (π h) * star (V.rep i h).trace).re := by
  have e (h : Gal E) (p : π h = 1) :
      (regular U (π h) * star (V.rep i h).trace).re =
        (Fintype.card (Gal K) : ℝ) * V.dim i := by
    rw [ho h p,Matrix.trace_one,Fintype.card_fin,star_natCast,p,regular_one]
    simp
  have p : 0 < (Fintype.card (Gal K) : ℝ) * V.dim i :=
    mul_pos (by positivity) (by exact_mod_cast V.pos i)
  rw [Complex.re_sum]
  refine Finset.sum_pos' (fun h _ => ?_) ⟨1,mem_univ _,by rw [e 1 (map_one π)]; exact p⟩
  by_cases a : π h = 1
  · rw [e h a]
    exact p.le
  rw [regular_eq,if_neg a,zero_mul,Complex.zero_re]

include hd hr in
theorem new_type (i : I) (hi : i ∉ Set.range ι) : ∃ h, π h = 1 ∧ V.rep i h ≠ 1 := by
  by_contra! old
  have h := regular_old_pos U V π i old
  rw [regular_new_orth U V π ι hd hr i hi,Complex.zero_re] at h
  exact (lt_irrefl _) h

variable [IsGalois ℚ E] [IsTotallyComplex E]

include hd hr in
theorem new_occurrence_zero (F : V.Continuation) (z : F.Occurrence) (hz : z.1 ∉ Set.range ι)
    (a : Signed (Gal K)) : F.spectrum.fourier (fun h => a (π h)) z = 0 :=
  fourier_new_occurrence F π z (new_type U V π ι hd hr z.1 hz) a

end RingPaper
