import Slots.Infinite

/-! Translate the finite chart payments into genuine tests at one
common level. All places are quantified before the finite reduction. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ATG.Cycle ATG.Cycle.Fine

namespace SlotBridge
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {A : Seam S G} {M ρ : ℝ} {a c : S}

def extendPin (L : Level G) (M : ℝ) (P : L.At M → ℝ) : L.All → ℝ :=
  Function.extend (L.place M) P 0

theorem extend_at (L : Level G) (M : ℝ) (P : L.At M → ℝ) (v : L.At M) :
    extendPin L M P (L.place M v) = P v :=
  (L.distinct M).extend_apply _ _ _

namespace Orbit
open scoped Classical
variable (v : PrimeChart G) (q : ℕ) (x : ℝ)

/-- Vol. I, local cost. Leave the entire extra term at equal time
arbitrary. In particular it may be the upper ramification integral. -/
def bookContact (extra : Label v → Label v → ℝ) (i j : Label v) :=
  unitFee v q * min (exp (x + dt v q i)) (exp (x + dt v q j)) +
    if dt v q i = dt v q j then extra i j else 0

/-- Opposite points are base and k. The self contact is infinite,
so its capped contribution is just the opposite contact. -/
def bookRate (extra : Label v → Label v → ℝ) (k : Label v) (ord : Bool) (j : Label v) : ℝ :=
  let m := bookContact v q x extra (base v) k
  if j = base v then m
  else min m (if ord then bookContact v q x extra (base v) j
    else if j = k then m else bookContact v q x extra k j)

def bookTerm (A : Seam S G) (a c : S) (g : G)
    (extra : Label v → Label v → ℝ) (k : Label v) (ord : Bool) (j : Label v) : ℝ :=
  (weight v q A a x g j + weight v q A c x g j) * bookRate v q x extra k ord j

theorem cross (extra : Label v → Label v → ℝ) (k : Label v) (ne : dt v q k ≠ 0) :
    bookContact v q x extra (base v) k = cap v q x k := by
  have e : dt v q (base v) = 0 := by simp [dt,base]
  rw [bookContact,e,if_neg (Ne.symm ne),add_zero,add_zero,cap]

/-- An error in the old *domain* of Rule 3 is visible even on two
labels of a single time. Disjoint labels alone do not imply cross. -/
theorem collision (extra : Label v → Label v → ℝ) (k : Label v)
    (same : dt v q k = 0) (pos : 0 < extra (base v) k) :
    cap v q x k < bookContact v q x extra (base v) k := by
  have e : dt v q (base v) = 0 := by simp [dt,base]
  rw [bookContact,e,if_pos same.symm,add_zero,cap]
  exact lt_add_of_pos_right _ pos

private theorem capped (extra : Label v → Label v → ℝ)
    (good : ∀ i j, 0 ≤ extra i j)
    (nn : ∀ t g, 0 ≤ v.ramification t g)
    (k i j : Label v) (bound : cap v q x k ≤ unitFee v q * exp (x + dt v q i)) :
    min (cap v q x k) (bookContact v q x extra i j) =
      min (cap v q x k) (contact v q x i j) := by
  unfold bookContact contact
  split
  · rename_i e
    rw [← e,min_self,min_eq_left (bound.trans (le_add_of_nonneg_right (good i j))),
      min_eq_left (bound.trans (le_add_of_nonneg_right (nn _ _)))]
  · rfl

theorem bookRate_eq (hq : q.Prime) (extra : Label v → Label v → ℝ)
    (good : ∀ i j, 0 ≤ extra i j)
    (nn : ∀ t g, 0 ≤ v.ramification t g)
    (k : Label v) (ne : dt v q k ≠ 0) (ord : Bool) (j : Label v) :
    bookRate v q x extra k ord j = rate v q x k ord j := by
  have unit : 0 ≤ unitFee v q :=
    div_nonneg (log_nonneg (by exact_mod_cast hq.one_le)) (by positivity)
  simp only [bookRate, cross v q x extra k ne, rate]
  by_cases e : j = base v
  · simp [e]
  rw [if_neg e,if_neg e]
  cases ord
  · simp only [Bool.false_eq_true,if_false]
    by_cases h : j = k
    · simp [h]
    rw [if_neg h,if_neg h]
    exact capped v q x extra good nn k k j (mul_le_mul_of_nonneg_left (min_le_right _ _) unit)
  · simp only [if_true]
    apply capped v q x extra good nn
    rw [show dt v q (base v) = 0 by simp [dt,base],add_zero]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) unit

end Orbit

structure Covers (L : Level G) (A : Seam S G) (a c : S) (p : L.All → ℝ) : Prop where
  timeOrder : ∀ x g y h, 0 < A.val a x g → 0 < A.val c y h → y < x
  effective : ∀ v, 0 ≤ p v
  infinite : ∀ (v : L.Arch) x g, 0 < A.val a x g → ∀ y i,
    Chart.other A c (L.conjugation v) g y i →
    ∃ t, IsGLB (fees (archMeasure A a (L.conjugation v) g)
      (archMeasure A c (L.conjugation v) g) (coord x) (if i then coord y else -coord y)) t ∧
      t ≤ p (.inl v)
  finite : ∀ q, q.Prime → ∀ (v : L.atPrime q) x g, 0 < A.val a x g →
    ∀ k : Orbit.Label (L.data q v), 0 < Orbit.weight (L.data q v) q A c x g k →
    ∀ ord (extra : Orbit.Label (L.data q v) → Orbit.Label (L.data q v) → ℝ),
      (∀ i j, 0 ≤ extra i j) →
      ∃ t, HasSum (Orbit.bookTerm (L.data q v) q x A a c g extra k ord) t ∧ t ≤ p (.inr ⟨q,v⟩)

/-- This theorem never uses Rule 3. It certifies its numerical hypothesis. -/
theorem covers (L : Level G) (F : Functions A) (hc : A.cut c)
    (wc : window A c (-M) (-1)) (ha : thin A M ρ a) (hρ : ρ < log 2)
    (P : L.At M → ℝ)
    (paid : ∀ v, 0 ≤ P v ∧ ∀ t ∈ ((L.places M).chart v).tests A c a, t ≤ P v) :
    Covers L A a c (extendPin L M P) := by
  have ca : A.cut a := by obtain ⟨_,_,_,_,_,_,t,_⟩ := ha; exact t
  have before : ∀ x g y h, 0 < A.val a x g → 0 < A.val c y h → y < x := by
    intro x g y h hx hy
    linarith [(thin_window ha _ _ hx).1,(wc _ _ hy).2]
  refine ⟨before,?_,?_,?_⟩
  · intro w
    by_cases h : ∃ v, L.place M v = w
    · obtain ⟨v,rfl⟩ := h
      rw [extend_at]
      exact (paid v).1
    simp [extendPin,Function.extend,h]
  · intro v x g hx y i hy
    rw [arch_one_colour L v ha hx]
    let t := fees ((axis A a g).map coord) (archMeasure A c (L.conjugation v) g)
      (coord x) (if i then coord y else -coord y)
    have ne : t.Nonempty := fee_witness F ca (thin_window ha) hc wc _ _ hx i hy
    refine ⟨sInf t, isGLB_csInf ne (fee_bound _ _ _ _),?_⟩
    change sInf t ≤ extendPin L M P (L.place M (.inl v))
    rw [extend_at]
    exact (paid (.inl v)).2 _ ⟨x,g,hx,y,i,hy,rfl⟩
  · intro q hq v x g hx k hk ord extra good
    have diff : Orbit.dt (L.data q v) q k ≠ 0 := by
      have lt := before x g _ _ hx hk
      intro eq
      rw [eq,add_zero] at lt
      exact lt_irrefl _ lt
    have matchTerm : Orbit.bookTerm (L.data q v) q x A a c g extra k ord =
        Orbit.term (L.data q v) q A a c x g k ord := by
      funext j
      rw [Orbit.bookTerm,Orbit.term,Orbit.bookRate_eq _ _ _ hq extra good
        (L.data q v).nonneg k diff]
    rw [matchTerm]
    have xw : x ∈ Set.Icc 1 M := thin_window ha x g hx
    obtain ⟨⟨r,rfl⟩,⟨j,rfl⟩⟩ := Orbit.blue_active (L.data q v) hq wc xw hk
    refine ⟨_, Orbit.full_sum (L.data _ v) F r ha hρ hc wc hx j ord,?_⟩
    change _ ≤ extendPin L M P (L.place M (.inr ⟨r,v⟩))
    rw [extend_at]
    exact (paid (.inr ⟨r,v⟩)).2 _ ⟨x,g,hx,j,ord,hk,rfl⟩

end SlotBridge
