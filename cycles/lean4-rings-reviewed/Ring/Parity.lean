import Ring.Matching
/-! Evaluate the matching polynomial at the origin without dividing by
any edge energy. The two signs come from k disjoint transpositions. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler
namespace RingPaper
variable {n : ℕ}


def altA (E : Edge n → ℝ) := ∏ i ∈ aSide n, E i
def altB (E : Edge n → ℝ) := ∏ i ∈ bSide n, E i

theorem times_alt (E : Edge n → ℝ) : altA E * altB E = ∏ i, E i := by
  rw [altA,altB,aSide,mul_comm,prod_mul_prod_compl]

private theorem blank (E : Edge n → ℝ) {M : Finset (Edge n)}
    (inM : M ∈ matchings (prev n)) (bad : ¬Perfect M) :
    piece 0 E univ M = 0 := by
  have q : vertices M ≠ univ := fun h => bad (covers_iff.mpr ⟨inM,h⟩)
  obtain ⟨i,u⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr q)
  rw [piece,prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,u⟩) (by rfl),mul_zero]

private theorem complete (E : Edge n → ℝ) {M : Finset (Edge n)} (p : Perfect M) :
    piece 0 E univ M = (-1:ℝ)^M.card * ∏ i ∈ M, E i := by
  rw [piece,(covers_iff.mp p).2,sdiff_self,show (⊥ : Finset (Edge n)) = ∅ from rfl,prod_empty,mul_one,← prod_const,← prod_mul_distrib]
  simp

theorem odd_zero (E : Edge n → ℝ) (h : (n+3)%2 = 1) : rimPoly 0 E = 0 := by
  unfold rimPoly model
  simp_rw [term_eq]
  exact sum_eq_zero fun _ m => blank E m fun p => by have := (perfect_iff.mp p).1; omega

theorem even_zero (E : Edge n → ℝ) (h : (n+3)%2 = 0) :
    rimPoly 0 E = (-1:ℝ)^((n+3)/2) * (altA E + altB E) := by
  have ne : aSide n ≠ bSide n := by
    intro e
    have u : (0 : Edge n) ∈ aSide n := by simp [memA]
    rw [e] at u
    simp [memB] at u
  have sub : ({aSide n,bSide n} : Finset _) ⊆ matchings (prev n) := by
    intro s t
    apply (covers_iff.mp _).1
    rw [perfect_iff]
    exact ⟨h,by simpa using t⟩
  unfold rimPoly model
  simp_rw [term_eq]
  rw [← sum_subset sub _ ,sum_pair ne,complete E (aPerfect h),complete E (bPerfect h),
    bCard,aCard,show n+3-(n+3)/2 = (n+3)/2 by omega,mul_add,altA,altB]
  · intro m hm h'
    apply blank E hm
    rw [perfect_iff]
    simpa [h] using h'

theorem uniform_even {c : ℝ} (h : (n+3)%2 = 0) :
    rimPoly (n:=n) 0 (fun _ => c) = 2 * (-1:ℝ)^((n+3)/2) * c^((n+3)/2) := by
  rw [even_zero _ h,altA,altB,prod_const,prod_const,aCard,bCard,
    show n+3-(n+3)/2 = (n+3)/2 by omega]
  ring

theorem triangle (w E : Edge 0 → ℝ) : rimPoly w E =
    w 0 * w 1 * w 2 - E 0 * w 2 - E 1 * w 0 - E 2 * w 1 := by
  have sets : matchings (prev 0) = {∅, {0}, {1}, {2}} := by decide
  unfold rimPoly model
  rw [sets]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp (config := { decide := true }) only [term, Fin.prod_univ_succ, Fin.prod_univ_zero, if_true, if_false]
  ring!

theorem square (w E : Edge 1 → ℝ) : rimPoly w E =
    w 0 * w 1 * w 2 * w 3 - E 0 * w 2 * w 3 - E 1 * w 0 * w 3 -
      E 2 * w 0 * w 1 - E 3 * w 1 * w 2 + E 0 * E 2 + E 1 * E 3 := by
  have sets : matchings (prev 1) = {∅, {0}, {1}, {2}, {3}, {0,2}, {1,3}} := by decide
  unfold rimPoly model
  rw [sets]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp (config := { decide := true }) only [term, Fin.prod_univ_succ, Fin.prod_univ_zero, if_true, if_false]
  ring!

end RingPaper
