import Slots.Translate

/-! 第一卷的切口函子。输入是一个扭转和一列切口。
这里不用有限图、环标签、截面、商、宽度或森林消失。 -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G} {n : ℕ}
    {D : Type*} [Category D] [Abelian D]

theorem Piece.lower_le (F : Functions A) {p : Piece n S I} (hp : p.Effective A)
    (X : Twist n S I) : Below A (p.lower X) X := by
  have pos (q : Side n) (x : ℝ) (g : G) : 0 ≤ A.val (p.seam q) x g := by
    cases p with
    | edge t a =>
      by_cases h : q = t
      · simp only [seam,if_pos h]
        exact F.nn _ hp _ _
      · simp [seam,h,F.zero]
    | pin => simp [seam,F.zero]
  refine ⟨fun i v => sub_le_self _ ?_,fun i x g => ?_,fun j x g => ?_⟩
  · cases p with
    | edge => exact le_rfl
    | pin j P =>
      by_cases h : i = j
      · simp only [pole,if_pos h]
        exact hp v
      · simp [pole,h]
  · simp only [lower,val_sub F]
    exact sub_le_self _ (pos _ _ _)
  · simp only [lower,val_sub F]
    exact sub_le_self _ (pos _ _ _)

def Permitted (A : Seam S G) (s : List (Piece n S I)) : Prop :=
  ∀ p ∈ s, p.Effective A

theorem Permitted.head {p : Piece n S I} {s : List (Piece n S I)}
    (h : Permitted A (p::s)) : p.Effective A := h _ (List.mem_cons_self ..)

theorem Permitted.tail {p : Piece n S I} {s : List (Piece n S I)}
    (h : Permitted A (p::s)) : Permitted A s := fun q hq => h q (List.mem_cons_of_mem _ hq)

structure Twists (n : ℕ) (A : Seam S G) (I : Type) (D : Type*) [Category D] [Abelian D] where
  obj : Twist n S I → CochainComplex D ℤ
  up : ∀ {X Y}, Below A X Y → (obj X ⟶ obj Y)
  ident : ∀ X, up (Below.refl A X) = 𝟙 _
  comp : ∀ {X Y Z} (h : Below A X Y) (k : Below A Y Z), up h ≫ up k = up (h.trans k)

namespace Twists

variable (R : Twists n A I D) (F : Functions A) {p : Piece n S I}
    (hp : p.Effective A) {X Y : Twist n S I}

def step (X : Twist n S I) := R.up (Piece.lower_le F hp X)

theorem square (h : Below A X Y) :
    R.step F hp X ≫ R.up h = R.up (lower_below F p h) ≫ R.step F hp Y := by
  rw [step,step,R.comp,R.comp]

theorem congr_map {X Y U V : CochainComplex D ℤ}
    (f : X ⟶ Y) (g : U ⟶ V) {a a' : X ⟶ U} {b b' : Y ⟶ V}
    {w : f ≫ b = a ≫ g} {w' : f ≫ b' = a' ≫ g} (ha : a = a') (hb : b = b') :
    mappingCone.map f g a b w = mappingCone.map f g a' b' w' := by
  subst a' b'
  rfl

def cut : Twists n A I D where
  obj X := mappingCone (R.step F hp X)
  up {X Y} h := mappingCone.map _ _ _ _ (R.square F hp h)
  ident X := (congr_map _ _ (R.ident _) (R.ident _) (w' := by rw [id_comp,comp_id])).trans
    (mappingCone.map_id _)
  comp h k := by
    rw [← mappingCone.map_comp]
    exact congr_map _ _ (R.comp _ _) (R.comp _ _)

/-- A genuine iterated cone on a list of divisors. Repetitions subtract
the same divisor more than once, as in the original definition. -/
def slot : (s : List (Piece n S I)) → Permitted A s → Twists n A I D
  | [], _ => R
  | _::s, ok => (slot s ok.tail).cut F ok.head

def enter (X : Twist n S I) :
    (s : List (Piece n S I)) → (ok : Permitted A s) → (R.obj X ⟶ (R.slot F s ok).obj X)
  | [], _ => 𝟙 _
  | _::s, ok => enter X s ok.tail ≫ mappingCone.inr ((R.slot F s ok.tail).step F ok.head X)

end Twists

variable [Fintype G] {L : Level G}

def model (R : Complexes n A L) (M : ℝ) : Twists n A (L.At M) R.Big where
  obj X := R.R (L.atBand M X)
  up {X Y} h := R.up (X:=L.atBand M X) (Y:=L.atBand M Y) (L.expand_below h)
  ident _ := R.ident _
  comp {X Y Z} h k := R.comp (X:=L.atBand M X) (Y:=L.atBand M Y) (Z:=L.atBand M Z)
    (L.expand_below h) (L.expand_below k)

end SlotBridge
