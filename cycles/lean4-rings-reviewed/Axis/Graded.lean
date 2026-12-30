import Axis.Dimension
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! A small abelian category of finite-support ℝ-graded rational
vector spaces. Only imported by the non-circularity controls. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

abbrev Fam := Discrete ℝ ⥤ Vector.Obj
def supp (V : Fam) := {r : ℝ | ¬IsZero (V.obj (.mk r))}
abbrev Bdd := {V : Fam // (supp V).Finite}
abbrev Gr := InducedCategory Fam (Subtype.val : Bdd → Fam)
abbrev forget : Gr ⥤ Fam := inducedFunctor (Subtype.val : Bdd → Fam)
abbrev atR (r : ℝ) := (evaluation (Discrete ℝ) Vector.Obj).obj (.mk r)

variable {J : Type} [SmallCategory J] [FinCategory J]

theorem supported (F : J ⥤ Gr) (V : Fam) (z : ∀ r, (∀ j, IsZero ((F ⋙ forget ⋙ atR r).obj j)) →
    IsZero ((atR r).obj V)) : (supp V).Finite := by
  apply (Set.finite_iUnion fun j => (show Bdd from F.obj j).property).subset
  intro r hr
  by_contra h
  apply hr
  apply z
  intro j
  by_contra c
  exact h (Set.mem_iUnion.mpr ⟨j,c⟩)

theorem small_limit (F : J ⥤ Gr) : (supp (limit (F ⋙ forget))).Finite := by
  apply supported F
  intro r t
  refine IsZero.of_iso ?_ (preservesLimitIso (atR r) (F ⋙ forget))
  rw [IsZero.iff_id_eq_zero]
  exact limit.hom_ext fun j => (t j).eq_of_tgt _ _

theorem small_colimit (F : J ⥤ Gr) : (supp (colimit (F ⋙ forget))).Finite := by
  apply supported F
  intro r t
  refine IsZero.of_iso ?_ (preservesColimitIso (atR r) (F ⋙ forget))
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun j => (t j).eq_of_src _ _

instance create (F : J ⥤ Gr) : CreatesLimit F forget :=
  createsLimitOfFullyFaithfulOfIso (show Bdd from ⟨_,small_limit F⟩) (Iso.refl _)

instance cocreate (F : J ⥤ Gr) : CreatesColimit F forget :=
  createsColimitOfFullyFaithfulOfIso (show Bdd from ⟨_,small_colimit F⟩) (Iso.refl _)

instance lims : HasFiniteLimits Gr where
  out _ _ _ := ⟨fun F => hasLimit_of_created F forget⟩

instance colims : HasFiniteColimits Gr where
  out _ _ _ := ⟨fun F => hasColimit_of_created F forget⟩

instance left : PreservesFiniteLimits forget where
  preservesFiniteLimits _ _ _ := ⟨fun {K} =>
    preservesLimit_of_createsLimit_and_hasLimit K forget⟩

instance right : PreservesFiniteColimits forget where
  preservesFiniteColimits _ _ _ := ⟨fun {K} =>
    preservesColimit_of_createsColimit_and_hasColimit K forget⟩

instance ab : Abelian Gr := by
  have : ∀ {X Y : Gr} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    suffices h : IsIso (forget.map (Abelian.coimageImageComparison f)) by
      exact isIso_of_reflects_iso _ forget
    rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso forget f).hom]
    infer_instance
  apply Abelian.ofCoimageImageComparisonIsIso

end RimEuler.Graded
