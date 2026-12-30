import ATG.Allowance

/-! Recover Arithmetic and Geometry from the same cochain diagram.
Only the unary deletion and missing-edge cases of the matching formula
enter here. Higher cohomology vanishes by the wide part of inertia. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
  {B : Control D} {L : Level G}

def normalForm (L : Level G) (w : Edge n → ℝ) (x : Edge n → Signed G) :
    Twist n (Signed G) (L.At 0) where
  unary i v := (w i - charges x i) * L.unit 0 v
  rim := x
  chord := 0

def fullWidth (L : Level G) (M : ℝ) (X : Twist n (Signed G) (L.At M)) :=
  widths (unaryMass (L.places M).β X) (src (seam G)) (incoming (seam G)) X.rim

theorem full_normal (h : ∑ v, L.archWeight v = 1)
    (w : Edge n → ℝ) (x : Edge n → Signed G) : fullWidth L 0 (normalForm L w x) = w := by
  funext i
  have e : unaryMass (L.places 0).β (normalForm L w x) i = w i - charges x i := by
    unfold unaryMass
    calc
      _ = (w i - charges x i) * ∑ v, (L.places 0).β v * L.unit 0 v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        simp only [normalForm]
        ring
      _ = _ := by rw [L.normalized h,mul_one]
  unfold fullWidth widths
  rw [e]
  simp only [charges,normalForm,prev]
  ring

theorem increase (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n)
    {a : Signed G} (ha : Effective a) :
    Below (seam G) (normalForm L w x)
      (normalForm L (w + inc i a) (Function.update x i (x i+a))) := by
  have eq : Function.update x i (x i+a) = x + Pi.single i a := by
    ext j : 1
    by_cases e : j = i
    · subst j; simp
    simp [e,Pi.single_eq_of_ne]
  rw [eq]
  refine ⟨?_,?_,fun _ _ _ => le_rfl⟩
  · intro j v
    simp only [inc,normalForm,charges,Pi.add_apply,map_add]
    exact le_of_eq (by ring)
  · intro j t g
    change (x j g).val t ≤ (x j g).val t + ((Pi.single i a : Edge n → Signed G) j g).val t
    apply le_add_of_nonneg_right
    by_cases e : j = i
    · subst j; rw [Pi.single_eq_same]; exact ha g t
    rw [Pi.single_eq_of_ne e]
    exact le_rfl

variable (R : Complexes n (seam G) L)

def χ (w : Edge n → ℝ) (x : Edge n → Signed G) := R.euler (L.atBand 0 (normalForm L w x))
def hzero (w : Edge n → ℝ) (x : Edge n → Signed G) :=
  R.len.val ((R.sections 0).obj (normalForm L w x))

theorem hzero_mono (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n)
    {a : Signed G} (ha : Effective a) :
    hzero R w x ≤ hzero R (w + inc i a) (Function.update x i (x i+a)) := by
  let f := (R.sections 0).map (increase w x i ha)
  have h := R.len.nn (cokernel f)
  rw [R.len.quotient] at h
  exact sub_nonneg.mp h

/-- Residual cohomological statements from Vol. I. All are for rim divisors.
There is no formula for the Euler value when every edge is non-null. -/
structure Deletion (B : Control D) (s : ℝ) : Prop where
  inertia : ∀ M (X : Twist n (Signed G) (L.At M)), X.chord = 0 →
    ∀ y, (∀ i, Allowance D (X.rim i) (y i)) →
    (∀ i, charges y i ≤ fullWidth L M X i) →
    ∀ j : ℕ, 0 < j → j ≤ n+3 → IsZero ((Hfun R.Big j).obj (R.R (L.atBand M X)))
  widths : ∀ M (X : Twist n (Signed G) (L.At M)), X.chord = 0 →
    R.euler (L.atBand M X) = χ R (fullWidth L M X) X.rim
  unary : ∀ (w : Edge n → ℝ) (x : Edge n → Signed G) i t,
    χ R (Function.update w i t) x - χ R w x =
      s * matchingValue n B.family (Function.update w i t) (packet B.P x) -
      s * matchingValue n B.family w (packet B.P x)
  forest : ∀ w x i, D.fourier (x i) = 0 →
    χ R w x = s * matchingValue n B.family w (packet B.P x)

namespace Deletion
variable {R} {s : ℝ} (E : Deletion R B s) (T : Padding B)
include E

theorem axis (w v : Edge n → ℝ) (x : Edge n → Signed G) :
    χ R w x - χ R v x = s * matchingValue n B.family w (packet B.P x) -
      s * matchingValue n B.family v (packet B.P x) := by
  classical
  let f (u : Edge n → ℝ) := χ R u x - s * matchingValue n B.family u (packet B.P x)
  let replace (U : Finset (Edge n)) (j : Edge n) := if j ∈ U then w j else v j
  have h (U) : f (replace U) = f v := by
    induction U using Finset.induction_on with
    | empty => simp [replace]
    | @insert i U hi ih =>
      have e : replace (insert i U) = Function.update (replace U) i (w i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [replace]
        simp [replace,hj]
      rw [e,← ih]
      unfold f
      linarith [E.unary (replace U) x i (w i)]
  have eq : f w = f v := by simpa [replace] using h univ
  unfold f at eq
  linarith

theorem wide (M : ℝ) (X : Twist n (Signed G) (L.At M)) (hc : X.chord = 0)
    (hw : ∀ j, T.K*‖packet B.P X.rim‖ ≤ fullWidth L M X j) :
    R.len.val ((R.sections M).obj X) = χ R (fullWidth L M X) X.rim := by
  obtain ⟨y,a,h⟩ := T.rim X.rim
  rw [← E.widths M X hc,R.of_wide _ (E.inertia M X hc y a (fun i => (h i).trans (hw i)))]
  rfl

def arithmetic (h : ∑ v, L.archWeight v = 1) : Arithmetic (Edge n) B.P where
  model w v := s * matchingValue n B.family w v
  regular := modelContinuous _ _
  chi := χ R
  axis := E.axis
  forest w x i p := E.forest w x i (by
    rw [← B.rep,show B.project (x i) = 0 from p,map_zero])
  K := T.K
  effective := Effective
  inc := inc
  small i x := by
    obtain ⟨y,e,m,q⟩ := T.supported i x
    exact ⟨y,e.1,m,q⟩
  sections := hzero R
  wide w x hw := by
    have e := E.wide T 0 (normalForm L w x) rfl (by
      rw [full_normal h]
      exact fun i => (hw i).le)
    rw [full_normal h] at e
    exact e.symm
  mono w x i a h := hzero_mono R w x i h

def geometry (h : ∑ v, L.archWeight v = 1) (M : ℝ)
    (reserve : (Edge n → Signed G) → (Fin n → Signed G) → Edge n → ℝ) :
    Geometry (seam G) (E.arithmetic T h) (L.places M).β where
  C := R.C
  len := R.len
  W := R.sections M
  need x y i := max (reserve x y i) (T.K*‖packet B.P x‖ - charges x i)
  wide X hc hw := by
    apply E.wide T M X hc
    intro i
    have v := (le_max_right _ _).trans (hw i)
    unfold charges at v
    unfold fullWidth Cycle.widths
    unfold prev at v
    linarith

end Deletion
end ATG.Cycle.Fine.Analytic
