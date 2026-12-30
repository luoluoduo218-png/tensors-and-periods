import Axis.TotalGraph
import Axis.Pull
import Axis.Source

/-! A single complex diagram on the full space of divisors. A pair
of coordinates (b,X) represents all seams exactly once. Restricting
to b fixed gives the previous Raw, not an unrelated family of Euler
functions or a separate normalization for each background. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

def Le (b c : Outside n G) :=
  ∀ e t g, (seam G).val (b e) t g ≤ (seam G).val (c e) t g

theorem Le.refl (b : Outside n G) : Le b b := fun _ _ _ => le_rfl

theorem Le.trans {a b c : Outside n G} (h : Le a b) (k : Le b c) : Le a c :=
  fun e t g => (h e t g).trans (k e t g)

universe u v

structure System (n : ℕ) (L : Level G) where
  C : Type
  [cat : Category.{0} C]
  [abelian : Abelian C]
  len : Length C
  Big : Type u
  [bigCat : Category.{v} Big]
  [bigAb : Abelian Big]
  embed : C ⥤ Big
  [full : embed.Full]
  [faithful : embed.Faithful]
  [leftExact : PreservesFiniteLimits embed]
  [rightExact : PreservesFiniteColimits embed]
  R : Outside n G → L.Divisor n (Signed G) → CochainComplex Big ℤ
  finite : ∀ b X j, ∃ U, Nonempty (embed.obj U ≅ (Hfun Big j).obj (R b X))
  up : ∀ {b c} {X Y : L.Divisor n (Signed G)}, Le b c → Below (seam G) X.val Y.val →
    (R b X ⟶ R c Y)
  ident : ∀ b X, up (X:=X) (Y:=X) (Le.refl b) (Below.refl _ _) = 𝟙 (R b X)
  comp : ∀ {a b c} {X Y Z : L.Divisor n (Signed G)}
    (f : Le a b) (g : Le b c) (h : Below (seam G) X.val Y.val)
    (k : Below (seam G) Y.val Z.val),
    up (X:=X) (Y:=Y) f h ≫ up (X:=Y) (Y:=Z) g k = up (X:=X) (Y:=Z) (f.trans g) (h.trans k)
  amplitude : ∀ b X j, j < 0 ∨ (n:ℤ)+3 < j → IsZero ((Hfun Big j).obj (R b X))
  single : ∀ b {X Y : L.Divisor n (Signed G)} (h : Below (seam G) X.val Y.val),
    Mix.Single X Y →
    IsZero ((Hfun Big (-1)).obj (mappingCone (up (X:=X) (Y:=Y) (Le.refl b) h)))

attribute [instance] System.cat System.abelian System.bigCat System.bigAb
  System.full System.faithful System.leftExact System.rightExact

variable (S : System n L)

def restrict (b : Outside n G) : Raw n (seam G) L where
  C := S.C
  len := S.len
  Big := S.Big
  embed := S.embed
  R X := S.R b X
  finite := S.finite b
  up {X Y} h := S.up (X:=X) (Y:=Y) (Le.refl b) h
  ident := S.ident b
  comp {X Y Z} h k := S.comp (X:=X) (Y:=Y) (Z:=Z) (Le.refl b) (Le.refl b) h k
  amplitude := S.amplitude b
  single {X Y} h := S.single b (X:=X) (Y:=Y) h

def atAll (X : Div n L M) (b : Outside n G) := atDiv (restrict S b).diagram X

def normalization := Paper.unitLength (restrict S 0).diagram

theorem normalization_nn : 0 ≤ normalization S := S.len.nn _


end AllPairs
end RimEuler
