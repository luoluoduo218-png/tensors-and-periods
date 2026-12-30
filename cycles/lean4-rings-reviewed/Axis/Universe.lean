import Axis.CellDivisor
import Axis.Volume

/-! Input from the frame. The same actual complex and maps restrict
to the place diagram used by the older slot, interpolation and ring proofs. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

universe u v

structure Diagram (n : ℕ) (L : Level G) where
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
  R : Divisor n L → CochainComplex Big ℤ
  finite : ∀ X j, ∃ U, Nonempty (embed.obj U ≅ (Hfun Big j).obj (R X))
  up : ∀ {X Y}, LEq X Y → (R X ⟶ R Y)
  ident : ∀ X, up (LEq.refl X) = 𝟙 (R X)
  comp : ∀ {X Y Z} (a : LEq X Y) (b : LEq Y Z), up a ≫ up b = up (a.trans b)
  amplitude : ∀ X j, j < 0 ∨ (n:ℤ)+3 < j → IsZero ((Hfun Big j).obj (R X))
  single : ∀ {X Y} (h : LEq X Y), Single X Y →
    IsZero ((Hfun Big (-1)).obj (mappingCone (up h)))

attribute [instance] Diagram.cat Diagram.abelian Diagram.bigCat Diagram.bigAb
  Diagram.full Diagram.faithful Diagram.leftExact Diagram.rightExact

variable (W : Diagram n L)

def base : AllPairs.System n L where
  C := W.C
  len := W.len
  Big := W.Big
  embed := W.embed
  R b A := W.R (embedPlaces b A)
  finite b A := W.finite (embedPlaces b A)
  up {_ _ A B} h k := W.up (embed_order (A:=A) (B:=B) h k)
  ident b A := W.ident (embedPlaces b A)
  comp {_ _ _ A B C} f g h k := W.comp (embed_order (A:=A) (B:=B) f h)
    (embed_order (A:=B) (B:=C) g k)
  amplitude b A := W.amplitude (embedPlaces b A)
  single b {_ _} _ t := W.single _ (embed_single b t)

theorem reference_complex :
    (base W).R 0 (L.atBand 0 (rectangle n L 0)) = W.R (reference n L) := by
  rw [reference_eq]; rfl

def finiteH (X : Divisor n L) : FiniteH W.embed (W.R X) :=
  fun j => ⟨(W.finite X j).choose,(W.finite X j).choose_spec.some⟩

def lambda := W.len.val ((finiteH W (reference n L)) 0).small

theorem reference_length : lambda W = normalization (base W) := by
  rw [lambda,reference_eq]
  rfl

/-- The arithmetic reference object, at width one on every axis.
The input is an isomorphism and its measured length. -/
def UnitObject : Prop :=
  ∃ A : W.C, W.len.val A = 1 ∧
    Nonempty (W.embed.obj A ≅ (Hfun W.Big 0).obj (W.R (reference n L)))

theorem normalized (u : UnitObject W) : lambda W = 1 := by
  obtain ⟨A,e,⟨i⟩⟩ := u
  exact (W.len.iso (W.embed.preimageIso
    (((finiteH W (reference n L)) 0).iso ≪≫ i.symm))).trans e

variable (X : Divisor n L)

def termAt := signedLength W.len (finiteH W X)

def chi := euler W.len (n+4) (finiteH W X)

theorem sums : HasSum (termAt W X) (chi W X) :=
  complete_sum _ _ _ fun j hj => W.amplitude X j (by omega)

theorem at_table (x : Div n L M) (b : Outside n G) :
    chi W (embedTable x b) = atAll (base W) x b := rfl

theorem term_table (x : Div n L M) (b : Outside n G) :
    termAt W (embedTable x b) = AllPairs.term (base W) x b := rfl

end RimEuler.Cells
