import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.Lattice
import ATG.Slots

/-! Work in a small abelian category containing the finite wide diagram.
All joins in this file are joins of actual subobjects. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ATG.Cycle.Fine
variable {C : Type} [Category.{0} C] [Abelian C] {W X Y : C}

/-- Additivity on the kernel-image-cokernel sequence. -/
structure Length (C : Type) [Category.{0} C] [Abelian C] where
  val : C → ℝ
  nn : ∀ M, 0 ≤ val M
  zero : ∀ M, IsZero M → val M = 0
  iso : ∀ {M N}, (M ≅ N) → val M = val N
  exact : ∀ {M N} (f : M ⟶ N), val N + val (Limits.kernel f) = val M + val (cokernel f)

namespace Length
variable (l : Length C)
theorem noLoss (f : X ⟶ Y) [Mono f] : l.val (Limits.kernel f) = 0 := by
  apply l.zero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι f)).mp
  simp [kernel.ι_of_mono]

theorem quotient (f : X ⟶ Y) [Mono f] : l.val (cokernel f) = l.val Y - l.val X := by
  have e := l.exact f
  rw [l.noLoss f] at e
  linarith

theorem monotone : Monotone fun U : Subobject W => l.val (U : C) := by
  intro U V le
  let i := Subobject.ofLE U V le
  have p := l.nn (cokernel i)
  rw [l.quotient] at p
  exact sub_nonneg.mp p
end Length

theorem killed {A B : Subobject W} (h : A ≤ B) (f : W ⟶ Y) (z : B.arrow ≫ f = 0) :
    A.arrow ≫ f = 0 := by
  rw [← Subobject.ofLE_arrow h,Category.assoc,z,comp_zero]

theorem killed_join {A B : Subobject W} (f : W ⟶ Y)
    (a : A.arrow ≫ f = 0) (b : B.arrow ≫ f = 0) : (A ⊔ B).arrow ≫ f = 0 :=
  killed (sup_le (le_kernelSubobject f A a) (le_kernelSubobject f B b)) f
    (kernelSubobject_arrow_comp _)

/-- The lower double slot and the map on double slots. -/
structure Square (A B G : Subobject W) where
  lower : C
  project : (G : C) ⟶ lower
  rise : lower ⟶ cokernel (A ⊔ B).arrow
  natural : G.arrow ≫ cokernel.π (A ⊔ B).arrow = project ≫ rise

theorem Square.contain {A B G : Subobject W} (sq : Square A B G) (h : sq.rise = 0) :
    G ≤ A ⊔ B := by
  have z : G.arrow ≫ cokernel.π (A ⊔ B).arrow = 0 := by rw [sq.natural,h,comp_zero]
  exact Subobject.le_of_comm _ (Abelian.monoLift_comp _ _ z)

/-- Map on path slots induced by adding a final cut. The lower
path quotient need only come with its canonical epimorphism. -/
structure Branch (L T : Subobject W) where
  source : C
  π : (T : C) ⟶ source
  [epi : Epi π]
  f : source ⟶ cokernel L.arrow
  natural : π ≫ f = T.arrow ≫ cokernel.π L.arrow

attribute [instance] Branch.epi

namespace Branch
variable {L T : Subobject W} (b : Branch L T)

def down : cokernel L.arrow ⟶ cokernel (L ⊔ T).arrow :=
  cokernel.desc _ (cokernel.π _) (killed le_sup_left _ (cokernel.condition _))

theorem down_spec : cokernel.π L.arrow ≫ down (L := L) (T := T) = cokernel.π (L ⊔ T).arrow :=
  cokernel.π_desc _ _ _

def toJoin : cokernel b.f ⟶ cokernel (L ⊔ T).arrow :=
  cokernel.desc b.f down (by
    apply (cancel_epi b.π).mp
    rw [← Category.assoc,b.natural,Category.assoc,down_spec,comp_zero]
    exact killed le_sup_right _ (cokernel.condition _))

def fromJoin : cokernel (L ⊔ T).arrow ⟶ cokernel b.f :=
  cokernel.desc _ (cokernel.π L.arrow ≫ cokernel.π b.f)
    (killed_join _ (by rw [← Category.assoc,cokernel.condition,zero_comp])
      (by rw [← Category.assoc,← b.natural,Category.assoc,cokernel.condition,comp_zero]))

def iso : cokernel b.f ≅ cokernel (L ⊔ T).arrow where
  hom := b.toJoin
  inv := b.fromJoin
  hom_inv_id := by
    apply (cancel_epi (cokernel.π b.f)).mp
    apply (cancel_epi (cokernel.π L.arrow)).mp
    rw [← Category.assoc (cokernel.π b.f),toJoin,cokernel.π_desc,← Category.assoc,down_spec,fromJoin,
      cokernel.π_desc,Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (L ⊔ T).arrow)).mp
    rw [← Category.assoc,fromJoin,cokernel.π_desc,Category.assoc,toJoin,
      cokernel.π_desc,down_spec,Category.comp_id]

theorem lengths (l : Length C) :
    l.val (cokernel L.arrow) =
      (l.val b.source - l.val (Limits.kernel b.f)) + (l.val W - l.val ((L ⊔ T : Subobject W) : C)) := by
  have h := l.exact b.f
  rw [l.iso b.iso,l.quotient (L ⊔ T).arrow] at h
  linarith
end Branch
end ATG.Cycle.Fine
