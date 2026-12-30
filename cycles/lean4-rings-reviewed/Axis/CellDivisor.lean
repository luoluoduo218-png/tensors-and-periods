import Axis.PinCells

/-! One pole on each axis and one oriented profile on every unordered
pair. The finite place tables are literal subdiagrams. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

@[ext] structure Divisor (n : ℕ) (L : Level G) where
  pole : Edge n → Pole L
  profile : Label n → Signed G

def embedPlaces (b : Outside n G) (X : L.Divisor n (Signed G)) : Divisor n L :=
  ⟨fromDiv X,Sum.elim (Sum.elim X.val.rim X.val.chord) b⟩

def embedTable (X : Div n L M) (b : Outside n G) := embedPlaces b (L.atBand M X)

def reference (n : ℕ) (L : Level G) : Divisor n L := ⟨fun _ => arch L,0⟩

theorem reference_eq : reference n L = embedTable (rectangle n L 0) 0 := by
  apply Divisor.ext
  · funext i
    change arch L = fromTable L 0 ((rectangle n L 0).unary i)
    rw [show (rectangle n L 0).unary i = L.unit 0 by
      funext v; simp [rectangle,realize,incident_zero,charges,src,incoming,dst]]
    rfl
  · funext e
    rcases e with (i|j)|k <;> rfl

variable (X Y : Divisor n L)

def LEq : Prop :=
  (∀ i t, (X.pole i).val t ≤ (Y.pole i).val t) ∧
  ∀ e t g, (seam G).val (X.profile e) t g ≤ (seam G).val (Y.profile e) t g

theorem LEq.refl : LEq X X := ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩

theorem LEq.trans {X Y Z : Divisor n L} (h : LEq X Y) (k : LEq Y Z) : LEq X Z :=
  ⟨fun i v => (h.1 i v).trans (k.1 i v),
   fun e t g => (h.2 e t g).trans (k.2 e t g)⟩

def Single : Prop :=
  (X.profile = Y.profile ∧ ∃ i, ∀ j, j ≠ i → X.pole j = Y.pole j) ∨
  (X.pole = Y.pole ∧ ∃ e, ∀ f, f ≠ e → X.profile f = Y.profile f)

theorem embed_order {b c : Outside n G} {A B : L.Divisor n (Signed G)}
    (h : AllPairs.Le b c) (k : Below (seam G) A.val B.val) :
    LEq (embedPlaces b A) (embedPlaces c B) := by
  constructor
  · rintro i (v|t)
    · exact k.1 i v
    · exact le_rfl
  · rintro ((i|j)|e)
    · exact k.2.1 i
    · exact k.2.2 j
    · exact h e

theorem embed_single (b : Outside n G) {A B : L.Divisor n (Signed G)}
    (h : Mix.Single A B) : Single (embedPlaces b A) (embedPlaces b B) := by
  have f (a : Component n) (u : ∀ c, c ≠ a → Mix.item A c = Mix.item B c)
      (i : Edge n) (e : .inl i ≠ a) : fromDiv A i = fromDiv B i := by
    have t : A.val.unary i = B.val.unary i := Sum.inl.inj (u (.inl i) e)
    apply Subtype.ext
    simp only [fromDiv,t]
  obtain ⟨i,a⟩ := h
  rcases i with i|e
  · left
    refine ⟨?_,i,fun j ne => f _ a j (fun t => ne (Sum.inl.inj t))⟩
    funext g
    rcases g with (r|d)|k
    · exact Sum.inr.inj (a (.inr (.inl r)) (by simp))
    · exact Sum.inr.inj (a (.inr (.inr d)) (by simp))
    · rfl
  · right
    refine ⟨funext fun i => f _ a i (by simp),.inl e,?_⟩
    rintro (s|k) ne
    · have t := a (.inr s) (fun eq => ne (congrArg Sum.inl (Sum.inr.inj eq)))
      rcases s with r|d <;> exact Sum.inr.inj t
    · rfl

end RimEuler.Cells
