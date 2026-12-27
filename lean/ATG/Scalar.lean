import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Degree six, saturation, and the scalar conductor in §5. All geometric
and integral-lattice inputs are explicit. -/
set_option autoImplicit false
noncomputable section
namespace ATG.Periods

theorem curve {x y : ℂ} (hx : x ≠ 0) (h : y^3 = x^6 - 1) :
    (y / x)^3 = x^3 - 1 / x^3 ∧
    (x^3 + 1/x^3)^2 = ((y/x)^2)^3 + 4 ∧
    (x^3 + 1/x^3 + (y/x)^3) / 2 = x^3 := by
  have eq : (y / x)^3 = x^3 - 1 / x^3 := by rw [div_pow,h]; field_simp; ring
  refine ⟨eq,?_,by rw [eq]; ring⟩
  rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, eq]
  field_simp
  ring

theorem differential {x y dx dy : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hB : x^3 + 1/x^3 ≠ 0) (h : y^3 = x^6 - 1) (dh : y^2 * dy = 2*x^5 * dx) :
    2 * (y/x) * ((dy*x - y*dx)/x^2) / (x^3 + 1/x^3) = 2 * dx / y := by
  rw [div_eq_iff hB]
  field_simp
  linear_combination 2*x^4*dh - 2*x^3*dx*h

theorem degree {d i : ℕ} (hi : d*i = 6) (mul : 3 ∣ d) (neq : d ≠ 3) :
    d = 6 ∧ i = 1 := by
  have h : d ∣ 6 := ⟨i,hi.symm⟩
  have b := Nat.le_of_dvd (by decide : 0 < 6) h
  have nz : d ≠ 0 := by intro z; simp [z] at hi
  have hd : d = 6 := by omega
  rw [hd] at hi
  omega

def eis (ζ c : ℂ) : Prop := ∃ a n : ℤ, c = (a:ℂ) + n*ζ
/-- Rounding in two real coordinates gives a point within distance < 1.
No result about the ring of integers of a number field is required. -/
theorem nearEisenstein {ζ : ℂ} (hζ : ζ^2+ζ+1 = 0) (hi : ζ.im ≠ 0) (c : ℂ) :
    ∃ u, eis ζ u ∧ ‖c-u‖ < 1 := by
  have cube : ζ^3 = 1 := by linear_combination (ζ-1)*hζ
  have unit : ‖ζ‖ = 1 := by
    have hn := congrArg norm cube
    rw [norm_pow,norm_one] at hn
    have fac : (‖ζ‖ - 1) * (‖ζ‖^2 + ‖ζ‖ + 1) = 0 := by linear_combination hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (by positivity))
  let b := round (c.im / ζ.im)
  let a := round (c.re - b*ζ.re)
  let u : ℂ := a + b*ζ
  refine ⟨u,⟨a,b,rfl⟩,?_⟩
  have h₁ : |(c-u).re| ≤ 1/2 := by
    simp only [u,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero]
    rw [add_comm,← sub_sub]
    exact abs_sub_round _
  have h₂ : |(c-u).im| ≤ 1/2 := by
    have eq : (c-u).im = (c.im/ζ.im - b)*ζ.im := by
      simp [u,sub_mul,div_mul_cancel₀ _ hi]
    rw [eq,abs_mul]
    simpa using mul_le_mul (abs_sub_round (c.im/ζ.im)) ((Complex.abs_im_le_norm ζ).trans unit.le)
      (abs_nonneg _) (by norm_num)
  have sq (t : ℝ) (h : |t| ≤ 1/2) : t*t ≤ 1/4 := by
    have b₀ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at b₀
    nlinarith
  have h := Complex.sq_norm (c-u)
  rw [Complex.normSq_apply] at h
  nlinarith [sq _ h₁,sq _ h₂]

theorem ellipticRing {ζ : ℂ} (hζ : ζ^2+ζ+1 = 0) (hi : ζ.im ≠ 0) (E : AddSubgroup ℂ)
    (stable : ∀ y ∈ E, ζ*y ∈ E)
    (shortest : ∃ p ∈ E, p ≠ 0 ∧ ∀ q ∈ E, q ≠ 0 → ‖p‖ ≤ ‖q‖)
    (c : ℂ) : (∀ y ∈ E, c*y ∈ E) ↔ eis ζ c := by
  have suff (u : ℂ) (hu : eis ζ u) (y : ℂ) (hy : y ∈ E) : u*y ∈ E := by
    obtain ⟨a,n,rfl⟩ := hu
    rw [add_mul,mul_assoc, ← smul_eq_mul, ← smul_eq_mul (n:ℂ),
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact E.add_mem (E.zsmul_mem hy a) (E.zsmul_mem (stable y hy) n)
  refine ⟨fun h => ?_,suff c⟩
  obtain ⟨p,hp,np,hmin⟩ := shortest
  obtain ⟨u,hu,lt⟩ := nearEisenstein hζ hi c
  by_cases eq : c = u
  · exact eq.symm ▸ hu
  have mem : (c-u)*p ∈ E := by
    rw [sub_mul]
    exact E.sub_mem (h _ hp) (suff u hu p hp)
  have ge := hmin _ mem (mul_ne_zero (sub_ne_zero.mpr eq) np)
  rw [norm_mul] at ge
  exact (not_lt_of_ge ge (mul_lt_of_lt_one_left (norm_pos_iff.mpr np) lt)).elim

def coeff (ζ : ℂ) (n : ℤ) : ℂ := n*(1+2*ζ)/6

theorem conductor {ζ : ℂ} (hi : ζ.im ≠ 0) (n : ℤ) :
    eis ζ (coeff ζ n) ↔ 6 ∣ n := by
  constructor
  · rintro ⟨a,b,h⟩
    unfold coeff at h
    have e := (div_eq_iff (by norm_num : (6:ℂ) ≠ 0)).mp h
    have im := congrArg Complex.im e
    have re := congrArg Complex.re e
    simp at im re
    have eq : ((n:ℝ) * 2 - (b:ℝ) * 6) * ζ.im = 0 := by linarith
    have aux := (mul_eq_zero.mp eq).resolve_right hi
    have hna : (n : ℝ) = 6 * a := by linear_combination re - ζ.re * aux
    exact ⟨a,by exact_mod_cast hna⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,2*k,?_⟩
    unfold coeff
    push_cast
    ring

theorem discriminant {ζ : ℂ} (h : ζ^2 + ζ + 1 = 0) :
    (6*ζ - 6*ζ^2)^2 = -108 := by
  linear_combination (36*ζ^2-108*ζ+108)*h

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def preserves (L : AddSubgroup V) (c : ℂ) := ∀ x ∈ L, c • x ∈ L

/-- Periods on the curve and the elliptic quotient. The unimodularity
assumption is a membership test against the integral intersection form. -/
structure Lattices (V : Type) [AddCommGroup V] [Module ℂ V] (ζ : ℂ) where
  L : AddSubgroup V
  E : AddSubgroup ℂ
  p : V →ₗ[ℂ] ℂ
  pull : ℂ →ₗ[ℂ] V
  sigma : V →ₗ[ℂ] V
  pushes : ∀ x ∈ L, p x ∈ E
  onto : ∀ y ∈ E, ∃ x ∈ L, p x = y
  pulls : ∀ y ∈ E, pull y ∈ L
  acts : ∀ x ∈ L, sigma x ∈ L
  degreeSix : ∀ y, p (pull y) = 6*y
  sigmaE : ∀ y, sigma (pull y) = ζ^2 • pull y
  sigmaK : ∀ x, p x = 0 → sigma x = ζ • x
  jacPair : V → V → ℝ
  ellPair : ℂ → ℂ → ℝ
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, jacPair x y = k
  unimodular : ∀ x, (∀ y ∈ E, ∃ k : ℤ, ellPair x y = k) → x ∈ E
  adjoint : ∀ y x, jacPair (pull y) x = ellPair y (p x)
  stable : ∀ y ∈ E, ζ*y ∈ E
  shortest : ∃ p ∈ E, p ≠ 0 ∧ ∀ q ∈ E, q ≠ 0 → ‖p‖ ≤ ‖q‖

namespace Lattices
variable {ζ : ℂ} (H : Lattices V ζ)

theorem saturated (y : ℂ) : H.pull y ∈ H.L ↔ y ∈ H.E := by
  refine ⟨fun hy => H.unimodular _ ?_, H.pulls _⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := H.onto u hu
  rw [← H.adjoint]
  exact H.integral _ hy x hx

theorem projector (hζ : ζ^2+ζ+1 = 0) (x : V) (a n : ℤ) :
    ((a:ℂ) + n * ζ) • x = (a • x + n • H.sigma x) + H.pull (coeff ζ n * H.p x) := by
  let y := H.p x / 6
  have hy : H.p (x - H.pull y) = 0 := by
    rw [map_sub,H.degreeSix]
    unfold y
    ring
  have hs := H.sigmaK _ hy
  rw [map_sub,H.sigmaE,smul_sub] at hs
  have ss : H.sigma x = ζ • x - (ζ - ζ^2) • H.pull y := by
    rw [sub_smul]
    exact sub_eq_iff_eq_add.mp hs |>.trans (by abel)
  have hc : coeff ζ n * H.p x = ((n:ℂ) * (ζ - ζ^2)) • y := by
    unfold coeff y
    rw [smul_eq_mul]
    linear_combination (n:ℂ)*H.p x/6*hζ
  rw [hc,map_smul,ss,← Int.cast_smul_eq_zsmul ℂ,← Int.cast_smul_eq_zsmul ℂ n]
  module

theorem scalar (hζ : ζ^2+ζ+1 = 0) (hi : ζ.im ≠ 0) (c : ℂ) :
    preserves H.L c ↔ ∃ a b : ℤ, c = (a:ℂ) + 6*b*ζ := by
  have move (a n : ℤ) :
      preserves H.L ((a:ℂ) + n * ζ) ↔ 6 ∣ n := by
    rw [← conductor hi, ← ellipticRing hζ hi H.E H.stable H.shortest]
    have e (x : V) (hx : x ∈ H.L) :
        ((a:ℂ) + n*ζ) • x ∈ H.L ↔ coeff ζ n * H.p x ∈ H.E := by
      rw [H.projector hζ,H.L.add_mem_cancel_left
        (H.L.add_mem (H.L.zsmul_mem hx a) (H.L.zsmul_mem (H.acts _ hx) n)), H.saturated]
    constructor
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := H.onto y hy
      exact (e x hx).mp (h x hx)
    · intro h x hx
      exact (e x hx).mpr (h _ (H.pushes x hx))
  constructor
  · intro h
    have q : eis ζ c := by
      apply (ellipticRing hζ hi H.E H.stable H.shortest _).mp
      intro y hy
      obtain ⟨x,hx,rfl⟩ := H.onto y hy
      simpa [smul_eq_mul] using H.pushes _ (h _ hx)
    obtain ⟨a,n,rfl⟩ := q
    obtain ⟨b,rfl⟩ := (move a n).mp h
    exact ⟨a,b,by push_cast; rfl⟩
  · rintro ⟨a,b,rfl⟩
    simpa using (move a (6*b)).mpr (dvd_mul_right _ _)
end Lattices
end ATG.Periods
