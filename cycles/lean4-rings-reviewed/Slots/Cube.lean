import Slots.Cone
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Image

/-!
A finite cube of twists. Subtracting the labels in T lowers a twist,
so T ⊆ U induces a map from U to T. Removing the first label in the
slot list has sign +1. Every other sign reverses in the source of
the cone. See Volume I, definition at lines 5698–5713.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
namespace SlotBridge

structure Cube (J : Type) (C : Type*) [Category C] [Abelian C] where
  obj : Finset J → CochainComplex C ℤ
  up : ∀ {T U}, T ⊆ U → (obj U ⟶ obj T)
  ident : ∀ T, up (Subset.refl T) = 𝟙 (obj T)
  comp : ∀ {T U V} (a : T ⊆ U) (b : U ⊆ V), up b ≫ up a = up (a.trans b)

namespace Cube

variable {J : Type} [DecidableEq J] {C : Type*} [Category C] [Abelian C]
  (X : Cube J C) {T U V : Finset J}

def inc (T : Finset J) (a : J) : X.obj (insert a T) ⟶ X.obj T :=
  X.up (subset_insert _ _)

theorem square (h : T ⊆ U) (a : J) :
    X.inc U a ≫ X.up h = X.up (insert_subset_insert a h) ≫ X.inc T a := by
  unfold inc
  rw [X.comp,X.comp]

private lemma congrMap {A B D E : CochainComplex C ℤ}
    (f : A ⟶ B) (g : D ⟶ E) {a a' : A ⟶ D} {b b' : B ⟶ E}
    {e : f ≫ b = a ≫ g} {e' : f ≫ b' = a' ≫ g}
    (ea : a = a') (eb : b = b') :
    mappingCone.map f g a b e = mappingCone.map f g a' b' e' := by
  subst a' b'
  rfl

def cut (a : J) : Cube J C where
  obj T := mappingCone (X.inc T a)
  up {T U} h := mappingCone.map (X.inc U a) (X.inc T a)
    (X.up (insert_subset_insert a h)) (X.up h) (X.square h a)
  ident T := (congrMap _ _ (X.ident _) (X.ident _) (e' := by rw [id_comp,comp_id])).trans
    (mappingCone.map_id _)
  comp h k := by
    rw [← mappingCone.map_comp]
    exact congrMap _ _ (X.comp _ _) (X.comp _ _)

theorem cut_square (h : T ⊆ U) (a : J) :
    mappingCone.inr (X.inc U a) ≫ (X.cut a).up h =
      X.up h ≫ mappingCone.inr (X.inc T a) := by
  exact (mappingCone.triangleMap _ _ _ _ (X.square h a)).comm₂

def total : List J → Cube J C
  | [] => X
  | a :: s => (total s).cut a

abbrev K (s : List J) (T : Finset J) := (X.total s).obj T

theorem total_nil : X.total [] = X := rfl
theorem total_cons (a : J) (s : List J) : X.total (a::s) = (X.total s).cut a := rfl

/-- The inclusion of the top corner as the empty subset summand. -/
def entry (T : Finset J) : ∀ s : List J, X.obj T ⟶ X.K s T
  | [] => 𝟙 _
  | a::s => entry T s ≫ mappingCone.inr ((X.total s).inc T a)

@[reassoc]
theorem entry_up (h : T ⊆ U) (s : List J) :
    X.entry U s ≫ (X.total s).up h = X.up h ≫ X.entry T s := by
  induction s with
  | nil => simp [entry,total]
  | cons a s ih =>
    simp only [entry, total_cons, assoc, cut_square]
    rw [← assoc, ih, assoc]

/-- Sufficient for computing H⁰. No lower vanishing is needed. -/
def Upper : Prop :=
  ∀ T (j : ℤ), 0 < j → IsZero ((H C j).obj (X.obj T))

theorem upper_total (u : X.Upper) (s : List J) : (X.total s).Upper := by
  induction s with
  | nil => exact u
  | cons a s ih =>
    intro T j hj
    exact cone_positive ((X.total s).inc T a) j (ih _ _ (by omega)) (ih T _ hj)

end Cube
end SlotBridge
