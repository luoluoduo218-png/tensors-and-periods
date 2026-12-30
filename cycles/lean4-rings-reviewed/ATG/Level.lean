import ATG.Places

/-! Build one finite place list from a common level, with all integer
displacements and inertia colours that can meet the time window. -/
set_option autoImplicit false
noncomputable section
open Real
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G]

def primeLimit (M : ℝ) := ⌈exp (2*M)⌉₊
def timeLimit (M : ℝ) := ⌈(2*M)/log 2⌉₊
abbrev Primes (M : ℝ) := {q : Fin (primeLimit M + 1) // q.val.Prime}
abbrev Shifts (M : ℝ) :=
  {m : Set.Icc (-(timeLimit M : ℤ)) (timeLimit M : ℤ) // m.val ≠ 0}

theorem displacement {q : ℕ} (hq : q.Prime) {m : ℤ} (hm : m ≠ 0) :
    log 2 ≤ log (q : ℝ) ∧ log (q : ℝ) ≤ |(m:ℝ) * log q| := by
  have h : log 2 ≤ log (q : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
  have r : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have l : 0 ≤ log (q:ℝ) := (log_pos (by norm_num : (1:ℝ)<2)).le.trans h
  rw [abs_mul,abs_of_nonneg l]
  exact ⟨h,le_mul_of_one_le_left l r⟩

/-- An active pair always supplies a member of the enumerated finite list. -/
theorem complete {q : ℕ} (hq : q.Prime) {M x : ℝ} (m : ℤ)
    (hx : x ∈ Set.Icc 1 M) (hy : x + (m:ℝ)*log q ∈ Set.Icc (-M) (-1)) :
    (∃ r : Primes M, r.val.val = q) ∧ (∃ j : Shifts M, j.val.val = m) := by
  obtain ⟨x₁,x₂⟩ := hx
  obtain ⟨y₁,y₂⟩ := hy
  have hm : m ≠ 0 := by
    intro h
    subst m; simp at y₂; linarith
  have l : 0 < log 2 := log_pos (by norm_num)
  have u : |(m:ℝ) * log q| ≤ 2*M := by rw [abs_le]; constructor <;> linarith
  obtain ⟨lo,up⟩ := displacement hq hm
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have le : (q:ℝ) ≤ (primeLimit M : ℝ) :=
    ((log_le_iff_le_exp qp).mp (up.trans u)).trans (Nat.le_ceil _)
  have ql : q ≤ primeLimit M := by exact_mod_cast le
  rw [abs_mul,abs_of_pos (l.trans_le lo)] at u
  have ml : |(m:ℝ)| ≤ (timeLimit M : ℝ) :=
    ((le_div_iff₀ l).mpr ((mul_le_mul_of_nonneg_left lo (abs_nonneg (m:ℝ))).trans u)).trans
      (Nat.le_ceil _)
  have mi : |m| ≤ (timeLimit M : ℤ) := by exact_mod_cast ml
  exact ⟨⟨⟨⟨q,Nat.lt_succ_of_le ql⟩,hq⟩,rfl⟩,⟨⟨⟨m,abs_le.mp mi⟩,hm⟩,rfl⟩⟩

theorem oneLabel {q : ℕ} (hq : q.Prime) {M x ρ : ℝ} (m : ℤ) {A : Seam S G} {a : S}
    (small : thin A M ρ a) (width : ρ < log 2) {g h : G} (hx : 0 < A.val a x g)
    (hy : 0 < A.val a (x+(m:ℝ)*log q) (g*h)) : m = 0 ∧ h = 1 := by
  obtain ⟨_,_,_,_,_,dia,_,_,band⟩ := small
  obtain ⟨x₁,x₂,g₁,_⟩ := band _ _ hx
  obtain ⟨y₁,y₂,g₂,_⟩ := band _ _ hy
  refine ⟨?_,mul_left_cancel (show g*h = g*1 from by rw [mul_one,g₂,g₁])⟩
  by_contra h
  obtain ⟨u,v⟩ := displacement hq h
  exact (not_lt_of_ge (u.trans v)) (by rw [abs_lt]; constructor <;> linarith)

structure PrimeChart (G : Type) [Group G] where
  inertia : Subgroup G
  frobenius : G
  ramification : ℝ → G → ℝ
  nonneg : ∀ t g, 0 ≤ ramification t g

namespace PrimeChart
variable (v : PrimeChart G) {M : ℝ}

def coset (m : ℤ) (i : v.inertia) := (i : G) * v.frobenius ^ m

theorem injective (m : ℤ) : Function.Injective (v.coset m) := by
  intro i j e
  exact Subtype.ext (mul_right_cancel e)

theorem colours (m : ℤ) (g : G) :
    (∃ i, v.coset m i = g) ↔ g * (v.frobenius ^ m)⁻¹ ∈ v.inertia := by
  constructor
  · rintro ⟨i,rfl⟩
    simp [coset]
  · intro h
    exact ⟨⟨_,h⟩,inv_mul_cancel_right _ _⟩

def orbit [Fintype G] (r : Primes M) : OrbitData G := by
  classical
  let Z := Shifts M × v.inertia
  let t (z : Z) := (z.1.val.val:ℝ) * log r.val.val
  let g (z : Z) := v.coset z.1.val.val z.2
  refine {
    Z := Z
    shift := t
    colour := g
    coeff := log r.val.val / (Fintype.card v.inertia : ℝ)
    nn := div_nonneg (log_nonneg (by exact_mod_cast r.property.one_le)) (by positivity)
    spacing := fun j => (displacement r.property j.1.property).1.trans
      (displacement r.property j.1.property).2
    extra := fun x k j => v.ramification (x + t k) ((g k)⁻¹ * g j) }
end PrimeChart

/-- Labels and local field constants at one level. Only prime indices are
used. A complex conjugation different from 1 distinguishes the two signs. -/
structure Level (G : Type) [Group G] where
  Arch : Type
  [archFinite : Fintype Arch]
  conjugation : Arch → G
  nontrivial : ∀ v, conjugation v ≠ 1
  involution : ∀ v, conjugation v * conjugation v = 1
  atPrime : ℕ → Type
  [primeFinite : ∀ q, Fintype (atPrime q)]
  data : ∀ q, atPrime q → PrimeChart G
  archWeight : Arch → ℝ
  archNN : ∀ v, 0 ≤ archWeight v
  primeWeight : ∀ q, atPrime q → ℝ
  primeNN : ∀ q v, 0 ≤ primeWeight q v

attribute [instance] Level.archFinite Level.primeFinite
namespace Level
variable (L : Level G)

theorem onlyPositiveSign {A : Seam S G} {M ρ : ℝ} {a : S} (h : thin A M ρ a)
    (v : L.Arch) (x : ℝ) (g : G) (hx : 0 < A.val a x g) (y : ℝ) :
    ¬ 0 < A.val a y (g * L.conjugation v) := by
  intro h'
  obtain ⟨_,_,_,_,_,_,_,_,band⟩ := h
  have e := (band _ _ h').2.2.1.trans (band _ _ hx).2.2.1.symm
  exact L.nontrivial v (mul_left_cancel (e.trans (mul_one g).symm))

def places [Fintype G] (M : ℝ) : Places G := by
  classical
  exact {
    P := L.Arch ⊕ (Σ r : Primes M, L.atPrime r.val.val)
    β := Sum.elim L.archWeight (fun v => L.primeWeight v.1.val.val v.2)
    nn := by
      rintro (v|v)
      · exact L.archNN v
      · exact L.primeNN _ v.2
    chart := Sum.elim (fun v => Chart.infinity (L.conjugation v))
      (fun v => Chart.prime ((L.data _ v.2).orbit v.1)) }

end Level
end ATG.Cycle.Fine
