import ATG.ArithmeticCycle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Relative labels, positive half-line localization and successive Rule 4
guards. The only smooth-function operations requested are ordinary
convolution, elementary bumps and the one-edge partition of Volume I. -/
set_option autoImplicit false
noncomputable section
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G]

structure Seam (S G : Type) [AddCommGroup S] [Group G] where
  val : S → ℝ → G → ℝ
  cut : S → Prop
  μ : S →+ ℝ
  ν : S →+ ℝ
  conv : S → S → S
  mass : ∀ {s}, cut s → 0 ≤ μ s
  mulμ : ∀ {s t}, cut s → cut t → μ (conv s t) = μ s * μ t
  mulν : ∀ {s t}, cut s → cut t → ν (conv s t) = ν s * ν t
  closed : ∀ {s t}, cut s → cut t → cut (conv s t)
  support : ∀ {s t z u}, cut s → cut t → 0 < val (conv s t) z u →
    ∃ x y g h, x+y = z ∧ g*h = u ∧ 0 < val s x g ∧ 0 < val t y h

variable (A : Seam S G)
def window (s : S) (l r : ℝ) : Prop :=
  ∀ x g, 0 < A.val s x g → l ≤ x ∧ x ≤ r

def ribbon (s : S) (l r height : ℝ) (g : G) : Prop :=
  A.cut s ∧ l ≤ r ∧ ∀ x h, 0 < A.val s x h →
    l ≤ x ∧ x ≤ r ∧ h = g ∧ A.val s x h ≤ height

def small (R ε : ℝ) (s : S) : Prop :=
  ∃ l r g, 1 ≤ l ∧ r ≤ R ∧ r-l ≤ ε ∧ ribbon A s l r ε g

def positive (s : S) := A.cut s ∧ ∃ R, window A s 1 R
def negative (s : S) := A.cut s ∧ ∃ L, window A s L (-1)

structure SmoothOps : Prop where
  split : ∀ s R ε, 1 ≤ R → 0 < ε → A.cut s → window A s 1 R →
    ∃ l : List S, l ≠ [] ∧ l.sum = s ∧ ∀ t ∈ l, small A R ε t
  bump : ∀ l r u ε g, l ≤ r → 0 < u → 0 < ε →
    ∃ t, ribbon A t (l-ε) (r+ε) u g ∧ ∀ z, l ≤ z → z ≤ r → A.val t z g = u

/-- The contact condition in units at the initial vertex of the path. -/
def dominates (s t H : S) := ∀ x y g h, 0 < A.val s x g → 0 < A.val t y h →
  A.val s x g + Real.exp (-x) * A.val t y h ≤ A.val H (x+y) (g*h)

theorem absoluteLabels {s t H : S} (h : dominates A s t H)
    (a b c : ℝ) (g j k : G) (hs : 0 < A.val s (a-b) (g*j⁻¹))
    (ht : 0 < A.val t (b-c) (j*k⁻¹)) :
    Real.exp a * A.val s (a-b) (g*j⁻¹) + Real.exp b * A.val t (b-c) (j*k⁻¹) ≤
    Real.exp a * A.val H (a-c) (g*k⁻¹) := by
  have e := mul_le_mul_of_nonneg_left (h _ _ _ _ hs ht) (Real.exp_pos a).le
  rw [mul_add,← mul_assoc,← Real.exp_add,show a + -(a-b) = b by ring,
    show a-b+(b-c) = a-c by ring, mul_assoc,← mul_assoc j⁻¹,inv_mul_cancel,one_mul] at e
  exact e

def pathConv (e : ℕ → S) : ℕ → S
  | 0 => e 0
  | k+1 => A.conv (pathConv e k) (e (k+1))

/-- All path edges up to k, plus the auxiliary seam from vertex 0 to
each next endpoint. At the first edge no auxiliary construction is needed. -/
structure Chain (e h : ℕ → S) (k : ℕ) : Prop where
  first : h 0 = e 0
  cuts : ∀ j ≤ k, A.cut (h j)
  step : ∀ j < k, dominates A (h j) (e (j+1)) (h (j+1))

def covers (s t : S) := ∀ x g, 0 < A.val s x g → 0 < A.val t x g

theorem chain (ops : SmoothOps A) (R ε : ℝ) (pos : 0 < ε) (tiny : ε ≤ 1)
    (e : ℕ → S) (k : ℕ) (pieces : ∀ j ≤ k, small A R ε (e j)) :
    A.cut (pathConv A e k) ∧ ∃ h, Chain A e h k ∧ covers A (pathConv A e k) (h k) ∧
      ∃ l r g, 1 ≤ l ∧ r ≤ (k+1:ℝ)*(R+1) ∧ r-l ≤ (3*k+1:ℝ)*ε ∧
        ribbon A (h k) l r ((k+1:ℝ)*ε) g := by
  induction k with
  | zero =>
    obtain ⟨l,r,g,hl,hr,hd,t⟩ := pieces 0 le_rfl
    refine ⟨t.1,e,⟨rfl,?_,by simp⟩,fun _ _ hx => hx,l,r,g,hl,?_,?_,?_⟩
    · intro j hj; have : j = 0 := by omega
      exact this.symm ▸ t.1
    · push_cast; linarith
    · simpa using hd
    · simpa using t
  | succ k ih =>
    obtain ⟨cs,h,ch,cov,l,r,g,hl,hr,hd,t⟩ := ih fun j hj => pieces _ (by omega)
    obtain ⟨p,q,b,hp,hq,hb,u⟩ := pieces (k+1) le_rfl
    obtain ⟨v,rv,top⟩ := ops.bump (l+p) (r+q) ((k+1+1:ℝ)*ε) ε (g*b)
      (add_le_add t.2.1 u.2.1) (by positivity) pos
    let H := Function.update h (k+1) v
    have prev (i : ℕ) (hi : i ≤ k) : H i = h i := Function.update_of_ne (by omega) _ _
    have last : H (k+1) = v := Function.update_self _ _ _
    have step : dominates A (h k) (e (k+1)) v := by
      intro x y f j hx hy
      obtain ⟨x₁,x₂,rfl',x₃⟩ := t.2.2 x f hx
      obtain ⟨y₁,y₂,rfl'',y₃⟩ := u.2.2 y j hy
      subst f j
      rw [top _ (add_le_add x₁ y₁) (add_le_add x₂ y₂)]
      have exp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith only [x₃,y₃,mul_le_of_le_one_left hy.le exp]
    refine ⟨A.closed cs u.1,H,⟨(prev _ (by omega)).trans ch.first,?_,?_⟩,?_,
      l+p-ε,r+q+ε,g*b,?_,?_,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hj
      · rw [last]; exact rv.1
      rw [prev i (by omega)]
      exact ch.cuts _ (by omega)
    · intro i hi
      rw [prev i (by omega)]
      by_cases he : i = k
      · subst i; rw [last]; exact step
      rw [prev (i+1) (by omega)]
      exact ch.step _ (by omega)
    · intro z a hz
      obtain ⟨x,y,f,j,rfl,rfl,hx,hy⟩ := A.support cs u.1 hz
      have hx' := cov _ _ hx
      rw [last]
      exact lt_of_lt_of_le (add_pos hx' (mul_pos (Real.exp_pos _) hy)) (step _ _ _ _ hx' hy)
    · linarith
    · push_cast; linarith
    · push_cast; linarith
    · rw [last]; simpa using rv

end ATG.Cycle.Fine
