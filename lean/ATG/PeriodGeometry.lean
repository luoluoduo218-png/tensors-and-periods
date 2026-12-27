import ATG.Periods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Algebra of the metric change and the first jet, the linear equations
and the exact-potential argument. -/
set_option autoImplicit false
noncomputable section
namespace ATG.Periods

/-- For the shear the imaginary entry is a·m+b·m². One of ±1 works. -/
theorem shear {a b : ℝ} (ha : a ≠ 0) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ a*m + b*(m:ℝ)^2 ≠ 0 := by
  by_cases h : a + b = 0
  · refine ⟨-1, Or.inr rfl, ?_⟩
    push_cast
    intro eq
    apply ha
    linarith
  exact ⟨1,Or.inl rfl,by simpa using h⟩

theorem supplement (B : Six →ₗ[ℝ] Two) (surj : Function.Surjective B) :
    ∃ D : Six →ₗ[ℝ] Four, ∀ s, B s = 0 → D s = 0 → s = 0 := by
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_prod] at h
  have dim : Module.finrank ℝ (LinearMap.ker B) = Module.finrank ℝ Four := by omega
  let E := LinearEquiv.ofFinrankEq (LinearMap.ker B) Four dim
  obtain ⟨D,hD⟩ := E.toLinearMap.exists_extend
  refine ⟨D,fun s hs hd => ?_⟩
  let u : LinearMap.ker B := ⟨s,hs⟩
  have hz : E u = 0 := by
    change E.toLinearMap u = 0
    rw [← hD]
    exact hd
  exact congrArg Subtype.val (E.map_eq_zero_iff.mp hz)

section Metric
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- w is the metric dual of dx⁰, so g w w is the inverse 00 component. -/
def changeSign (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w x y : E) : ℝ :=
  g x y - (2 / g w w) * (g w x) * (g w y)

theorem involution (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w : E) (h : g w w ≠ 0) :
    (∀ x, changeSign g w (-w) x = g w x) ∧
    changeSign g w (-w) (-w) = - g w w ∧
    ∀ x y, changeSign g w x y - 2 / changeSign g w (-w) (-w) * g w x * g w y = g x y := by
  have eq (x) : changeSign g w (-w) x = g w x := by
    simp [changeSign]
    field_simp
    ring
  have neg : changeSign g w (-w) (-w) = - g w w := by simp [eq]
  refine ⟨eq,neg,fun x y => ?_⟩
  rw [neg]
  unfold changeSign
  ring

theorem positive (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w : E)
    (sym : ∀ x, g x w = g w x) (hw : g w w < 0)
    (spatial : ∀ x, g w x = 0 → x ≠ 0 → 0 < g x x)
    (x : E) (nx : x ≠ 0) : 0 < changeSign g w x x := by
  have nz := hw.ne
  by_cases h : g w x = 0
  · simpa [changeSign,h] using spatial x h nx
  let z := x - (g w x / g w w) • w
  have orth : g w z = 0 := by simp [z,div_mul_cancel₀ _ nz]
  have ge : 0 ≤ g z z := by
    by_cases e : z = 0
    · simp [e]
    exact (spatial z orth e).le
  have id : changeSign g w x x = g z z - (g w x)^2 / g w w := by
    simp only [z,changeSign,map_sub,LinearMap.sub_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,sym x]
    field_simp
    ring
  rw [id]
  exact sub_pos.mpr ((div_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hw).trans_le ge)
end Metric

/-- T is the desired change in first metric derivatives. Lowering the
upper index absorbs g and allows the old coordinate jet to be subtracted. -/
def hess {ι : Type} (T : ι → ι → ι → ℝ) (a b c : ι) : ℝ :=
  (T a b c + T b a c - T c a b) / 2

theorem firstJet {ι : Type} (T : ι → ι → ι → ℝ) (sym : ∀ a b c, T a b c = T a c b) :
    (∀ a b c, hess T a b c = hess T b a c) ∧
    ∀ a b c, hess T a b c + hess T a c b = T a b c := by
  constructor
  · intro a b c
    unfold hess
    linarith only [sym c a b]
  · intro a b c
    unfold hess
    linarith only [sym a b c]

/-- Exterior derivative argument on the neighborhood. dh is d tr(γ S).
The two summands in this derivative come from the two block factors. -/
theorem curvature {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B]
    (d : A →ₗ[ℝ] B) (ω ρ α dh Sdγ γdS : A)
    (conn : (2 : ℝ) • ω = -(ρ + γdS)) (product : dh = Sdγ + γdS)
    (exactTerm : d dh = 0) (potential : Sdγ = (2 : ℝ) • α + ρ) : d ω = d α := by
  have cancel : (2 : ℝ) • ω + dh = (2 : ℝ) • α := by
    rw [conn,product,potential]
    abel
  have h := congrArg d cancel
  simp only [map_add, map_smul, exactTerm, add_zero] at h
  exact (smul_right_injective B (by norm_num : (2 : ℝ) ≠ 0)) h

theorem pointwiseLift {X : Type} (L : X → Six ≃ₗ[ℝ] Six) (r : X → Six)
    (U : Set X) (support : ∀ x ∉ U, r x = 0) :
    ∃ s : X → Six, (∀ x, L x (s x) = r x) ∧ (∀ x ∉ U, s x = 0) := by
  exact ⟨fun x => (L x).symm (r x),fun x => (L x).apply_symm_apply _,
    fun x hx => by simp [support x hx]⟩
end ATG.Periods
