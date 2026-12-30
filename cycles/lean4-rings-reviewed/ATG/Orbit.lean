import ATG.Coordinate

/-! The finite list at a prime consists of the nonzero time shifts
m log p and the individual colours of their inertia cosets on this band.
The two orders of a test are explicit, including the self term. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}

structure OrbitData (G : Type) where
  Z : Type
  [fin : Fintype Z]
  shift : Z → ℝ
  colour : Z → G
  coeff : ℝ
  nn : 0 ≤ coeff
  spacing : ∀ j, log 2 ≤ |shift j|
  extra : ℝ → Z → Z → ℝ

attribute [instance] OrbitData.fin
namespace OrbitData
variable (O : OrbitData G) (A : Seam S G) (c : S)

def radius (x : ℝ) (j : O.Z) := exp (x + O.shift j)
def coeffAt (x : ℝ) (j : O.Z) := O.coeff * min (exp x) (O.radius x j)
def wt (x : ℝ) (g : G) (j : O.Z) := A.val c (x + O.shift j) (g * O.colour j)
def potential (x : ℝ) (g : G) := ∑ j, O.wt A c x g j * O.coeffAt x j

/-- The value at j=k is already capped. At distinct equal-time
points only the genuine ramification term enters. -/
def charge (x : ℝ) (k j : O.Z) : ℝ := by
  classical
  exact if j = k then O.coeffAt x k
    else O.coeff * min (O.radius x k) (O.radius x j) +
      if O.shift k = O.shift j then O.extra x k j else 0

def test (a : S) (x : ℝ) (g : G) (k : O.Z) (order : Bool) :=
  A.val a x g * O.coeffAt x k +
    ∑ j, O.wt A c x g j * min (O.coeffAt x k) (if order then O.coeffAt x j
      else O.charge x k j)

theorem kernel_nn (F : Functions A) (cc : A.cut c) (x : ℝ) (g : G) :
    0 ≤ O.potential A c x g := by
  exact sum_nonneg fun j _ => mul_nonneg (F.nn _ cc _ _)
    (mul_nonneg O.nn (le_min (exp_pos _).le (exp_pos _).le))

theorem regular (F : Functions A) (cc : A.cut c) (g : G) :
    Continuous fun t => O.potential A c t g := by
  apply continuous_finset_sum
  intro j _
  apply Continuous.mul
  · exact (F.smooth c cc (g * O.colour j)).continuous.comp
      (continuous_id.add continuous_const)
  · exact continuous_const.mul
      (continuous_id.rexp.min (continuous_id.add continuous_const).rexp)

theorem unique {M ρ : ℝ} {a : S} (thinA : thin A M ρ a) (lt : ρ < log 2)
    {x : ℝ} {g : G} (hx : 0 < A.val a x g) (j : O.Z) (i : G) :
    ¬ 0 < A.val a (x + O.shift j) i := by
  intro h
  obtain ⟨_,_,_,_,_,dia,_,_,band⟩ := thinA
  obtain ⟨x₁,x₂,_⟩ := band _ _ hx
  obtain ⟨y₁,y₂,_⟩ := band _ _ h
  exact (not_lt_of_ge (O.spacing j)) (by rw [abs_lt]; constructor <;> linarith)

theorem read (F : Functions A) (cc : A.cut c) {M ρ K : ℝ}
    (wc : window A c (-M) (-1)) (large : O.coeff ≤ K) {a : S}
    (th : thin A M ρ a) {x : ℝ} {g : G} (hx : 0 < A.val a x g)
    (k : O.Z) (hk : 0 < O.wt A c x g k) (ord : Bool) :
    Nonempty (AtPrime (O.test A c a x g k ord) (O.potential A c x g) ρ K) := by
  classical
  have bound : O.radius x k ≤ 1 :=
    exp_le_one_iff.mpr (le_trans (wc _ _ hk).2 (by norm_num))
  have small : A.val a x g ≤ ρ := by
    obtain ⟨_,_,_,_,_,_,_,_,band⟩ := th
    exact (band _ _ hx).2.2.2
  refine ⟨{
    Z := O.Z
    lDivInertia := O.coeff
    positive := O.nn
    X := exp x
    Y := O.radius x k
    radius := O.radius x
    height := A.val a x g
    small := small
    h0 := hx.le
    cap := (mul_le_of_le_one_right O.nn ((min_le_right _ _).trans bound)).trans large
    colorWeight := O.wt A c x g
    nn := fun _ => F.nn c cc _ _
    extra := fun j => O.charge x k j - O.coeff * min (O.radius x k) (O.radius x j)
    ram := ?_
    order := ord
    raw := ?_
    potential := rfl }⟩
  · intro j
    by_cases h : O.shift k = O.shift j
    · left; simp [radius,h]
    right
    have ne : j ≠ k := fun e => h (congrArg O.shift e.symm)
    simp [charge,h,ne]
  · simp [test,coeffAt]

end OrbitData
end ATG.Cycle.Fine
