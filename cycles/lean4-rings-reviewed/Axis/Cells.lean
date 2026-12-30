import Axis.Global

/-! Vol. I L1069–1097. An honest function on the disjoint union, so
relations from subdivisions and overlaps are respected pointwise. At the
number-field level only primes have nonempty finite-place fibres. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] {L : Level G} {n : ℕ} {M : ℝ}

abbrev Point (L : Level G) := L.All ⊕ (ℝ × G)

inductive Cell (L : Level G) where
  | place (v : L.All)
  | time (a b : ℝ) (lt : a < b) (g : G)

open scoped Classical in
def indicator : Cell L → Point L → ℝ
  | .place v => Sum.elim (fun w => if w = v then 1 else 0) 0
  | .time a b _ g => Sum.elim 0 fun p =>
      if p.2 = g then (Set.Ico a b).indicator (fun _ => 1) p.1 else 0

def poles (L : Level G) := Submodule.span ℝ (Set.range (indicator (L:=L)))

abbrev Pole (L : Level G) := ↥(poles L)

def atom (c : Cell L) : Pole L :=
  ⟨indicator c,Submodule.subset_span ⟨_,rfl⟩⟩

def Effective (B : Pole L) : Prop := ∀ t, 0 ≤ B.val t

theorem atom_effective (c : Cell L) : Effective (atom c) := by
  rintro (v|⟨t,g⟩) <;> cases c <;> simp [atom,indicator,Set.indicator]
  all_goals split_ifs <;> norm_num

theorem nonnegative_zero : Effective (0 : Pole L) := fun _ => le_rfl

theorem nonnegative_add {B C : Pole L} (u : Effective B) (v : Effective C) :
    Effective (B+C) := fun t => add_nonneg (u t) (v t)

theorem nonnegative_mul {B : Pole L} {a : ℝ} (h : 0 ≤ a) (u : Effective B) :
    Effective (a • B) := fun t => mul_nonneg h (u t)

/-- A positive decomposition exists before any identity about Euler
values is available. No disjointness or continuity of the pole is needed. -/
theorem split (P : Pole L) :
    ∃ A B : Pole L, Effective A ∧ Effective B ∧ P = A - B := by
  rcases P with ⟨p,hp⟩
  unfold poles at hp
  induction hp using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c,rfl⟩ := h
    exact ⟨atom c,0,atom_effective c,nonnegative_zero,(sub_zero _).symm⟩
  | zero => exact ⟨0,0,nonnegative_zero,nonnegative_zero,(sub_zero _).symm⟩
  | add x y hx hy ix iy =>
    obtain ⟨A,B,a,b,e⟩ := ix
    obtain ⟨C,D,c,d,f⟩ := iy
    refine ⟨A+C,B+D,nonnegative_add a c,nonnegative_add b d,?_⟩
    change (⟨x,hx⟩ : Pole L) + ⟨y,hy⟩ = _
    rw [e,f]
    abel
  | smul r x hx ix =>
    obtain ⟨A,B,a,b,e⟩ := ix
    rcases le_total 0 r with h|h
    · refine ⟨r • A,r • B,nonnegative_mul h a,nonnegative_mul h b,?_⟩
      change r • (⟨x,hx⟩ : Pole L) = _
      rw [e,smul_sub]
    · have t := neg_nonneg.mpr h
      refine ⟨(-r) • B,(-r) • A,nonnegative_mul t b,nonnegative_mul t a,?_⟩
      change r • (⟨x,hx⟩ : Pole L) = _
      rw [e]
      apply Subtype.ext
      funext t
      change r * (A.val t - B.val t) = -r * B.val t - -r * A.val t
      ring

end RimEuler.Cells
