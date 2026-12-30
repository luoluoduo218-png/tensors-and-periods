import Axis.Graded

/-! An actual length with every nonnegative real in its range.
The sums have finite support. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

abbrev proj (r : ℝ) := forget ⋙ atR r
def piece (X : Gr) (r : ℝ) := |r| * Vector.length.val ((proj r).obj X)

theorem supported_piece (X : Gr) : (Function.support (piece X)).Finite := by
  apply (show Bdd from X).property.subset
  intro r z h
  change IsZero ((proj r).obj X) at h
  exact z (by rw [piece,Vector.length.zero _ h,mul_zero])

theorem finite (X : Gr) : Summable (piece X) := summable_of_finite_support (supported_piece X)

def size : Length Gr where
  val X := ∑' r, piece X r
  nn X := tsum_nonneg (fun r => mul_nonneg (abs_nonneg r) (Vector.length.nn _))
  zero X z := by
    have t (r) : piece X r = 0 := by
      rw [piece,Vector.length.zero _ ((proj r).map_isZero z),mul_zero]
    simp [t]
  iso e := tsum_congr (fun r => congrArg (|r| * ·) (Vector.length.iso ((proj r).mapIso e)))
  exact {X Y} f := by
    rw [← (finite Y).tsum_add (finite _),← (finite X).tsum_add (finite _)]
    apply tsum_congr
    intro r
    unfold piece
    rw [← mul_add,← mul_add,Vector.length.iso (PreservesKernel.iso (proj r) f),
      Vector.length.iso (PreservesCokernel.iso (proj r) f),Vector.length.exact ((proj r).map f)]

def spot (r : ℝ) : Fam := Discrete.functor fun x => if x = r then Vector.line else 0

def token (r : ℝ) : Gr := by
  refine (show Bdd from ⟨spot r,(Set.finite_singleton r).subset ?_⟩)
  intro x t
  by_contra d
  apply t
  change IsZero (if x = r then Vector.line else 0)
  rw [if_neg (show x ≠ r from d)]
  exact isZero_zero _

theorem token_val (r : ℝ) : size.val (token r) = |r| := by
  change ∑' t, piece (token r) t = _
  rw [tsum_eq_single r]
  · change |r| * Vector.length.val (if r = r then Vector.line else 0) = _
    rw [if_pos rfl,Vector.one,mul_one]
  · intro t d
    change |t| * Vector.length.val (if t = r then Vector.line else 0) = _
    rw [if_neg d,Vector.length.zero _ (isZero_zero _),mul_zero]

def bar (r : ℝ) : Gr := if r = 0 then 0 else token r

theorem bar_val (r : ℝ) : size.val (bar r) = |r| := by
  unfold bar
  split
  · rename_i e
    rw [size.zero _ (isZero_zero _),e,abs_zero]
  · exact token_val r

end RimEuler.Graded
