import ATG.Orbit

/-! Assemble the local tests from places on the band, using the same
kernel for the supremum bound and for the two-seam explicit formula. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Real
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G]

inductive Chart (G : Type) where
  | infinity (σ : G)
  | prime (orbit : OrbitData G)

structure Places (G : Type) where
  P : Type
  [fin : Fintype P]
  β : P → ℝ
  nn : ∀ v, 0 ≤ β v
  chart : P → Chart G

attribute [instance] Places.fin
namespace Chart
variable (A : Seam S G) (c : S)

def value (v : Chart G) (x : ℝ) (g : G) : ℝ :=
  match v with
  | .infinity σ => archValue A c σ x g
  | .prime O => O.potential A c x g

def size (v : Chart G) (g : G) : ℝ :=
  match v with
  | .infinity σ => (archMeasure A c σ g).real Set.univ
  | .prime O => O.coeff

def other (σ g : G) (y : ℝ) (i : Bool) :=
  0 < A.val c y (if i then g else g*σ)

def bids (v : Chart G) (a : S) (x : ℝ) (g : G) (t : ℝ) : Prop :=
  match v with
  | .infinity σ =>
    ∃ y i, other A c σ g y i ∧
      t = sInf (fees ((axis A a g).map coord) (archMeasure A c σ g)
        (coord x) (if i then coord y else -coord y))
  | .prime O =>
    ∃ k ord, 0 < O.wt A c x g k ∧ t = O.test A c a x g k ord

def tests (v : Chart G) (a : S) : Set ℝ :=
  {t | ∃ x g, 0 < A.val a x g ∧ v.bids A c a x g t}

variable {A c} {M K ρ : ℝ}
theorem read (v : Chart G) (F : Functions A) (cc : A.cut c) (wc : window A c (-M) (-1))
    (K₂ : 2 ≤ K) (bound : ∀ g, v.size A c g ≤ K)
    {a : S} (pr : 0 < ρ) (small : ρ < min 1 (log 2)) (th : thin A M ρ a)
    {t : ℝ} (ht : t ∈ v.tests A c a) :
    ∃ x g, 0 < A.val a x g ∧ (Nonempty (AtInfinity t (v.value A c x g) ρ K 1) ∨
      Nonempty (AtPrime t (v.value A c x g) ρ K)) := by
  obtain ⟨x,g,hx,b⟩ := ht
  refine ⟨x,g,hx,?_⟩
  cases v with
  | prime O =>
    obtain ⟨k,ord,hk,rfl⟩ := b
    exact Or.inr (O.read _ _ F cc wc (bound g) th hx k hk ord)
  | infinity σ =>
    obtain ⟨y,i,hy,rfl⟩ := b
    obtain ⟨fin,mass,near⟩ := light F th hx (small.le.trans (min_le_left _ _))
    have x₁ : 1 ≤ x := by
      obtain ⟨_,_,_,h,_,_,_,_,band⟩ := th
      exact h.trans (band _ _ hx).1
    have y₂ : y ≤ -1 := (wc _ _ hy).2
    have kp : ρ ≤ K*ρ := le_mul_of_one_le_left pr.le (by linarith)
    letI := fin
    letI := arch_finite F cc wc σ g
    refine Or.inl ⟨{
      H := (axis A a g).map coord
      C := archMeasure A c σ g
      x := coord x
      y := if i then coord y else -coord y
      apart := apart ?_ x₁
      radius := near.mono (fun _ hu => hu.trans (mul_le_mul_of_nonneg_right K₂ pr.le))
      separated := (arch_far F cc wc σ g).mono (fun _ hu => apart hu x₁)
      area := mass.trans ((pow_le_pow_left₀ pr.le kp 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
      mass := bound g
      raw := rfl
      potential := rfl }⟩
    cases i <;> simpa using coord_big y₂
end Chart

/-- No bounds, moduli or regularity assumptions are inputs of Places. -/
def Places.atlas [Finite G] (p : Places G) (A : Seam S G) (F : Functions A) (c : S)
    (M : ℝ) (cc : A.cut c) (wc : window A c (-M) (-1)) : Atlas A c M := by
  classical
  letI := Fintype.ofFinite G
  let k (j : p.P × G) := |(p.chart j.1).size A c j.2|
  let K := 2 + ∑ j, k j
  have nn (j) (_ : j ∈ (univ : Finset (p.P × G))) : 0 ≤ k j := abs_nonneg _
  have hk : 2 ≤ K := le_add_of_nonneg_right (sum_nonneg nn)
  have large (v : p.P) (g : G) : (p.chart v).size A c g ≤ K := by
    have h : k (v,g) ≤ ∑ j, k j := single_le_sum nn (mem_univ (v,g))
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left (by norm_num)))
  refine {
    Place := p.P
    β := p.β
    βpos := p.nn
    V := fun v => (p.chart v).value A c
    nn := ?_
    regular := ?_
    tests := fun a v => (p.chart v).tests A c a
    K := K
    gap := 1
    radius := min 1 (log 2)
    hk := by linarith
    hg := zero_lt_one
    hr := lt_min zero_lt_one (log_pos (by norm_num))
    read := fun _ pr lt _ _ th v _ ht => (p.chart v).read F cc wc hk (large v) pr lt th ht }
  · intro v x g _
    cases p.chart v with
    | prime O => exact O.kernel_nn _ _ F cc _ _
    | infinity σ =>
      exact div_nonneg (integral_nonneg (fun _ => by unfold kernel; positivity)) (by norm_num)
  · intro v g
    cases p.chart v with
    | prime O => exact (O.regular _ _ F cc g).continuousOn
    | infinity σ => exact arch_cont F cc wc σ g

end ATG.Cycle.Fine
