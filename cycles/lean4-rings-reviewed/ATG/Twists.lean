import ATG.PathSlots
import ATG.Smooth

/-! The subposet required on one finite band. Poles have a separate
coordinate at each place. The only additional seams are chords from
vertex zero to vertices 2,...,N-2. The final guard is on the closing
pair, not on an extra chord. -/
set_option autoImplicit false
noncomputable section
open Finset CategoryTheory
namespace ATG.Cycle.Fine
variable {S G I : Type} [AddCommGroup S] [Group G] {n : ℕ} {A : Seam S G}

abbrev Tag (n : ℕ) := Edge n ⊕ (Fin (n+1) ⊕ Unit)
def edgeTag (n k : ℕ) : Tag n := .inl (Fin.ofNat' (n+3) k)
def guardTag (n : ℕ) : ℕ → Tag n
  | 0 => edgeTag n 0
  | i+1 => .inr (.inl (Fin.ofNat' (n+1) i))

def lastTag (n : ℕ) : Bool → Tag n
  | false => .inl (close n)
  | true => .inr (.inr ())

theorem path_tag (i : Fin (n+2)) : edgeTag n i.val = Sum.inl i.castSucc := by
  unfold edgeTag
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by omega : i.val < n+3)

theorem aux_tag (i : Fin (n+1)) : guardTag n (i.val+1) = Sum.inr (.inl i) := by
  rw [guardTag]
  congr 2
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

structure Twist (n : ℕ) (S I : Type) where
  unary : Edge n → I → ℝ
  rim : Edge n → S
  chord : Fin n → S

def Below (A : Seam S G) (X Y : Twist n S I) :=
  (∀ i v, X.unary i v ≤ Y.unary i v) ∧
  (∀ i x g, A.val (X.rim i) x g ≤ A.val (Y.rim i) x g) ∧
  (∀ i x g, A.val (X.chord i) x g ≤ A.val (Y.chord i) x g)

theorem Below.refl (A : Seam S G) (X : Twist n S I) : Below A X X :=
  ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem Below.trans {X Y Z : Twist n S I} (a : Below A X Y) (b : Below A Y Z) :
    Below A X Z :=
  ⟨fun i v => (a.1 i v).trans (b.1 i v),fun i x g => (a.2.1 i x g).trans (b.2.1 i x g),
    fun i x g => (a.2.2 i x g).trans (b.2.2 i x g)⟩

/-- The given widths b are unary widths. The common positive direction
u has weighted mass one. P is the effective pin on the final vertex. -/
def twist (u P : I → ℝ) (b : Edge n → ℝ) (x d : Edge n → S)
    (h : ℕ → S) (U : Finset (Tag n)) : Twist n S I where
  unary := fun i v => b i * u v -
    if i = close n ∧ lastTag n true ∈ U then P v else 0
  rim := fun i => x i + (if Sum.inl i ∈ U then 0 else d i) -
    if i = close n ∧ guardTag n (n+1) ∈ U then h (n+1) else 0
  chord := fun j => 0 - if guardTag n (j.val+1) ∈ U then h (j.val+1) else 0

theorem val_sub (F : Functions A) (s t : S) (x : ℝ) (g : G) :
    A.val (s-t) x g = A.val s x g - A.val t x g := by
  have eq := F.add (s-t) t x g
  rw [sub_add_cancel] at eq
  linarith

theorem twist_mono (F : Functions A) (u P : I → ℝ) (b : Edge n → ℝ) (x d : Edge n → S)
    (h : ℕ → S) (hp : ∀ i, 0 ≤ P i) (hd : ∀ i, A.cut (d i))
    (hh : ∀ i ≤ n+1, A.cut (h i)) {T U : Finset (Tag n)} (inc : T ⊆ U) :
    Below A (twist u P b x d h U) (twist u P b x d h T) := by
  have piece (i : Tag n) (z : S) (hz : A.cut z) (r : ℝ) (g : G) :
      A.val (if i ∈ T then z else 0) r g ≤ A.val (if i ∈ U then z else 0) r g := by
    by_cases hi : i ∈ T
    · simp [hi,inc hi]
    rw [if_neg hi,F.zero]
    split
    · exact F.nn _ hz _ _
    · exact (F.zero _ _).ge
  refine ⟨?_,?_,?_⟩
  · intro i v
    simp only [twist]
    apply sub_le_sub_left
    by_cases hc : i = close n
    · simp only [hc,true_and]
      by_cases e : lastTag n true ∈ T
      · simp [e,inc e]
      simp only [if_neg e]
      split <;> simp [hp]
    simp [hc]
  · intro i r g
    simp only [twist,val_sub F,F.add]
    apply sub_le_sub
    · apply add_le_add_left
      by_cases hi : Sum.inl i ∈ T
      · simp [hi,inc hi]
      rw [if_neg hi]
      split
      · rw [F.zero]; exact F.nn _ (hd _) _ _
      · exact le_rfl
    · by_cases e : i = close n
      · simp only [e,true_and]; exact piece _ _ (hh _ le_rfl) _ _
      simp [e]
  · intro j r g
    simp only [twist,val_sub F]
    exact sub_le_sub_left (piece _ _ (hh _ (by omega)) _ _) _

/-- The category-valued section functor on this poset. -/
structure SectionFunctor (n : ℕ) (A : Seam S G) (I C : Type) [Category.{0} C] [Abelian C] where
  obj : Twist n S I → C
  map : ∀ {X Y}, Below A X Y → (obj X ⟶ obj Y)
  [mono : ∀ {X Y} (h : Below A X Y), Mono (map h)]
  ident : ∀ X, map (Below.refl A X) = 𝟙 (obj X)
  comp : ∀ {X Y Z} (h : Below A X Y) (k : Below A Y Z), map h ≫ map k = map (h.trans k)

attribute [instance] SectionFunctor.mono

def SectionFunctor.cube {C : Type} [Category.{0} C] [Abelian C]
    (W : SectionFunctor n A I C) (f : Finset (Tag n) → Twist n S I)
    (o : ∀ {T U}, T ⊆ U → Below A (f U) (f T)) : WideCube (Tag n) C where
  W := fun T => W.obj (f T)
  up := fun h => W.map (o h)
  ident := fun _ => W.ident _
  comp := fun _ _ => W.comp _ _

end ATG.Cycle.Fine
