import Slots.Grid

/-! An arbitrary increase between finite-band divisors splits into
changes of a single unary component or a single seam. The two ends
need not have been given on the same band. -/
set_option autoImplicit false
noncomputable section
open Finset Real ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {n : ℕ} {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
  {A : Seam S G} {L : Level G} {M N : ℝ}

theorem place_increase (L : Level G) (h : M ≤ N) (x : L.At M) :
    ∃ y : L.At N, L.place N y = L.place M x := by
  rcases x with a|⟨q,u⟩
  · exact ⟨.inl a,rfl⟩
  · have le : primeLimit M ≤ primeLimit N :=
      Nat.ceil_mono (exp_le_exp.mpr (by linarith))
    let r : Primes N := ⟨⟨q.val.val,lt_of_lt_of_le q.val.isLt (Nat.succ_le_succ le)⟩,q.property⟩
    exact ⟨.inr ⟨r,u⟩,rfl⟩

omit [AddCommGroup S] in
theorem reband (L : Level G) (h : M ≤ N) (x : Twist n S (L.At M)) :
    ∃ y : Twist n S (L.At N), L.expand N y = L.expand M x := by
  let D := L.expand M x
  let y : Twist n S (L.At N) := ⟨fun i v => D.unary i (L.place N v),x.rim,x.chord⟩
  refine ⟨y,twist_ext ?_ (fun _ => rfl) (fun _ => rfl)⟩
  intro i v
  by_cases hv : ∃ w, L.place N w = v
  · obtain ⟨w,rfl⟩ := hv
    exact (L.distinct N).extend_apply _ _ _
  have hv' : ¬ ∃ w, L.place M w = v := by
    rintro ⟨w,rfl⟩
    exact hv (place_increase L h w)
  simp [Level.expand,Function.extend,hv,hv']

omit [AddCommGroup S] in
/-- No assumption that the choices of bands agree. -/
theorem together (X Y : L.Divisor n S) :
    ∃ N, ∃ x y : Twist n S (L.At N), L.expand N x = X.val ∧ L.expand N y = Y.val := by
  obtain ⟨M,x,hx⟩ := X.property
  obtain ⟨N,y,hy⟩ := Y.property
  obtain ⟨x',e⟩ := reband L (le_max_left M N) x
  obtain ⟨y',f⟩ := reband L (le_max_right M N) y
  exact ⟨_,x',y',e.trans hx,f.trans hy⟩

abbrev Component (n : ℕ) := Edge n ⊕ Side n

namespace Mix
variable (X Y : L.Divisor n S) (T : Finset (Component n))

def chooseRows {I : Type} (X Y : Twist n S I) (T : Finset (Component n)) : Twist n S I where
  unary i := if .inl i ∈ T then Y.unary i else X.unary i
  rim i := if .inr (.inl i) ∈ T then Y.rim i else X.rim i
  chord j := if .inr (.inr j) ∈ T then Y.chord j else X.chord j

def between : L.Divisor n S := by
  refine ⟨chooseRows X.val Y.val T,?_⟩
  obtain ⟨N,x,y,ex,ey⟩ := together X Y
  refine ⟨N,chooseRows x y T,?_⟩
  rw [← ex,← ey]
  exact twist_ext (fun i v => by
    by_cases h : Sum.inl i ∈ T <;> simp [chooseRows,h,Level.expand])
    (fun _ => rfl) (fun _ => rfl)

omit [AddCommGroup S] in
theorem start : between X Y ∅ = X := by
  apply Subtype.ext
  apply twist_ext <;> simp [between,chooseRows]

omit [AddCommGroup S] in
theorem finish : between X Y univ = Y := by
  apply Subtype.ext
  apply twist_ext <;> simp [between,chooseRows]

def item (Z : L.Divisor n S) : Component n → ((L.All → ℝ) ⊕ S)
  | .inl i => .inl (Z.val.unary i)
  | .inr (.inl i) => .inr (Z.val.rim i)
  | .inr (.inr j) => .inr (Z.val.chord j)

def Single : Prop := ∃ a, ∀ b, b ≠ a → item X b = item Y b

omit [AddCommGroup S] in
theorem one (a : Component n) : Single (between X Y T) (between X Y (insert a T)) := by
  refine ⟨a,?_⟩
  rintro (i|i|j) h <;> simp [item,between,chooseRows,h]

theorem below (h : Below A X.val Y.val) {U V : Finset (Component n)} (hu : U ⊆ V) :
    Below A (between X Y U).val (between X Y V).val := by
  refine ⟨?_,?_,?_⟩
  · intro i v
    by_cases hi : Sum.inl i ∈ U
    · simp [between,chooseRows,hi,hu hi]
    simp only [between,chooseRows,if_neg hi]
    split <;> first | exact le_rfl | exact h.1 i v
  · intro i r g
    by_cases hi : Sum.inr (Sum.inl i) ∈ U
    · simp [between,chooseRows,hi,hu hi]
    simp only [between,chooseRows,if_neg hi]
    split <;> first | exact le_rfl | exact h.2.1 i r g
  · intro j r g
    by_cases hj : Sum.inr (Sum.inr j) ∈ U
    · simp [between,chooseRows,hj,hu hj]
    simp only [between,chooseRows,if_neg hj]
    split <;> first | exact le_rfl | exact h.2.2 j r g

end Mix
end SlotBridge
