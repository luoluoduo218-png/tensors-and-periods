import Slots.Mix

/-!
Remove even the corner-level injectivity field of the legacy input.
Use only the single-slot negative bound from Vol. I Rule 2, for one
coordinate at a time. All changes may be noncompact seam increases.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset CochainComplex
open ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

universe u v
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {n : ℕ} {A : Seam S G} {L : Level G}

/-- The same finite-cohomology data as Complexes, without inject.
One unary divisor or one seam may vary in the last field. -/
structure Raw (n : ℕ) (A : Seam S G) (L : Level G) where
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
  R : L.Divisor n S → CochainComplex Big ℤ
  finite : ∀ X j, ∃ U, Nonempty (embed.obj U ≅ (Hfun Big j).obj (R X))
  up : ∀ {X Y : L.Divisor n S}, Below A X.val Y.val → (R X ⟶ R Y)
  ident : ∀ X, up (X:=X) (Y:=X) (Below.refl A _) = 𝟙 (R X)
  comp : ∀ {X Y Z : L.Divisor n S} (h : Below A X.val Y.val) (k : Below A Y.val Z.val),
    up h ≫ up k = up (h.trans k)
  amplitude : ∀ X j, j < 0 ∨ (n:ℤ)+3 < j → IsZero ((Hfun Big j).obj (R X))
  single : ∀ {X Y : L.Divisor n S} (h : Below A X.val Y.val), Mix.Single X Y →
    IsZero ((Hfun Big (-1)).obj (mappingCone (up h)))

attribute [instance] Raw.cat Raw.abelian Raw.bigCat Raw.bigAb
  Raw.full Raw.faithful Raw.leftExact Raw.rightExact
namespace Raw

variable (Q : Raw n A L) {X Y Z : L.Divisor n S}

theorem refl_mono (h : Below A X.val Y.val) (e : X = Y) :
    Mono ((H Q.Big 0).map (Q.up (X:=X) (Y:=Y) h)) := by
  subst Y
  rw [Q.ident,CategoryTheory.Functor.map_id]
  infer_instance

theorem comp_mono (h : Below A X.val Y.val) (k : Below A Y.val Z.val)
    (m : Mono ((H Q.Big 0).map (Q.up (X:=X) (Y:=Y) h))) (a : Mix.Single Y Z) :
    Mono ((H Q.Big 0).map (Q.up (X:=X) (Y:=Z) (h.trans k))) := by
  haveI := mono_of_cone (Q.up (X:=Y) (Y:=Z) k) 0 (Q.single (X:=Y) (Y:=Z) k a)
  rw [← Q.comp (X:=X) (Y:=Y) (Z:=Z) h k,Functor.map_comp]
  infer_instance

private theorem part_mono (h : Below A X.val Y.val) (T : Finset (Component n)) :
    Mono ((H Q.Big 0).map (Q.up (X:=Mix.between X Y ∅) (Y:=Mix.between X Y T)
      (Mix.below X Y h (empty_subset T)))) := by
  induction T using Finset.induction_on with
  | empty => exact Q.refl_mono _ rfl
  | @insert a T _ ih =>
    exact Q.comp_mono (X:=Mix.between X Y ∅) (Y:=Mix.between X Y T)
      (Z:=Mix.between X Y (insert a T))
      (Mix.below X Y h (empty_subset T)) (Mix.below X Y h (subset_insert a T))
      ih (Mix.one X Y T a)

/-- No monicity of sections, intersections, or quotient maps is a premise. -/
theorem inject (h : Below A X.val Y.val) :
    Mono ((H Q.Big 0).map (Q.up (X:=X) (Y:=Y) h)) := by
  have m := Q.part_mono (X:=X) (Y:=Y) h Finset.univ
  have tr : ∀ (X' Y' : L.Divisor n S) (w : Below A X'.val Y'.val), X' = X → Y' = Y →
      Mono ((H Q.Big 0).map (Q.up (X:=X') (Y:=Y') w)) →
      Mono ((H Q.Big 0).map (Q.up (X:=X) (Y:=Y) h)) := by
    rintro _ _ _ rfl rfl hm
    exact hm
  exact tr _ _ _ (Mix.start X Y) (Mix.finish X Y) m

def diagram : Complexes n A L where
  C := Q.C
  len := Q.len
  Big := Q.Big
  embed := Q.embed
  R := Q.R
  finite := Q.finite
  up {X Y} h := Q.up (X:=X) (Y:=Y) h
  ident := Q.ident
  comp {X Y Z} h k := Q.comp (X:=X) (Y:=Y) (Z:=Z) h k
  inject {X Y} h := Q.inject (X:=X) (Y:=Y) h
  amplitude := Q.amplitude

end Raw
end SlotBridge
