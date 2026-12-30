import Axis.RealLength

/-! For any real r this complex has a fixed degree-zero line of
length one, and a positive or negative Euler adjustment above it. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

def term (r : ℝ) (j : ℤ) : Gr :=
  if j = 0 then token 1 else if j = 1 then bar (max (1-r) 0)
  else if j = 2 then bar (max (r-1) 0) else 0

def model (r : ℝ) : CochainComplex Gr ℤ where
  X := term r
  d _ _ := 0

def read (r : ℝ) (j : ℤ) : (H Gr j).obj (model r) ≅ term r j :=
  ((model r).isoHomologyπ _ j rfl rfl).symm ≪≫ (model r).iCyclesIso j _ rfl rfl

def values (r : ℝ) : FiniteH (𝟭 Gr) (model r) :=
  fun j => ⟨term r j,(read r j).symm⟩

theorem outside (r : ℝ) (j : ℤ) (d : j < 0 ∨ 2 < j) : IsZero ((H Gr j).obj (model r)) := by
  apply IsZero.of_iso _ (read r j)
  rw [term,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact isZero_zero _

theorem unit (j : ℤ) (d : 0 < j) : IsZero ((H Gr j).obj (model 1)) := by
  apply IsZero.of_iso _ (read 1 j)
  simp [term,bar,d.ne',isZero_zero]

theorem measured (r : ℝ) (j : ℤ) : size.val (term r j) =
    if j = 0 then 1 else if j = 1 then max (1-r) 0 else if j = 2 then max (r-1) 0 else 0 := by
  simp only [term]
  split_ifs <;> simp [token_val,bar_val,abs_of_nonneg (le_max_right (1-r) 0),
    abs_of_nonneg (le_max_right (r-1) 0),size.zero _ (isZero_zero _)]

theorem total (r : ℝ) (m : ℕ) : euler size (m+3) (values r) = r := by
  change ∑ j ∈ range (m+3), (-1:ℝ)^j * size.val (term r j) = r
  induction m with
  | zero =>
    norm_num [sum_range_succ,measured]
    rcases le_total r 1 with z|z
    · rw [max_eq_left (sub_nonneg.mpr z),max_eq_right (sub_nonpos.mpr z)]; ring
    · rw [max_eq_right (sub_nonpos.mpr z),max_eq_left (sub_nonneg.mpr z)]; ring
  | succ m ih =>
    rw [show m.succ+3 = m+3+1 by omega,sum_range_succ,ih,measured,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero,add_zero]

end RimEuler.Graded
