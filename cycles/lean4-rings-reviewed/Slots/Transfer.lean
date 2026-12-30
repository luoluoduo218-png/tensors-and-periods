import Slots.Comparison

/-! Descent of the two consequences needed in the cycle proof.
No faithfulness assumption occurs in the comparison itself. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset
open ATG.Cycle.Fine
namespace SlotBridge

variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]
    {D : Type*} [Category D] [Abelian D]

theorem rise_used (W : WideCube J C) {T : Finset J} (P : Finset J)
    {a : J} (ha : a ∈ T) : IsIso (W.rise T P a) := by
  apply (show ∀ (V : Finset J) (h : T ⊆ V), V = T → IsIso (descend W h P) from ?_)
    (insert a T) (subset_insert a T) (insert_eq_of_mem ha)
  rintro _ _ rfl
  rw [descend_id]
  infer_instance

namespace Link
variable {W : WideCube J C} {X : Cube J D} {F : C ⥤ D}
    [PreservesFiniteColimits F] [F.Faithful] (e : Link W X F) (u : X.Upper)
    (s : List J) (T : Finset J) (a : J)
include e u

theorem rise_zero_iff :
    W.rise T (labels s) a = 0 ↔ (H D 0).map ((X.total s).inc T a) = 0 := by
  let v := e.compare u s
  constructor
  · intro h
    apply (cancel_epi (v.iso (insert a T)).hom).mp
    rw [← v.rise,h,F.map_zero,zero_comp,comp_zero]
  · intro h
    apply F.map_injective
    apply (cancel_mono (v.iso T).hom).mp
    rw [v.rise,h,comp_zero,F.map_zero,zero_comp]

theorem rise_mono (z : IsZero ((H D (-1)).obj (X.K (a::s) T))) :
    Mono (W.rise T (labels s) a) := by
  let v := e.compare u s
  haveI := mono_of_cone ((X.total s).inc T a) 0 z
  apply F.mono_of_mono_map
  haveI : Mono (F.map (W.rise T (labels s) a) ≫ (v.iso T).hom) := by
    rw [v.rise]
    infer_instance
  exact mono_of_mono _ (v.iso T).hom

/-- The geometric input is needed only on actual arithmetic corners.
A repeated label in a finite set is not repeated subtraction. -/
theorem rise_mono_clean
    (z : Disjoint T (labels (a::s)) → IsZero ((H D (-1)).obj (X.K (a::s) T))) :
    Mono (W.rise T (labels s) a) := by
  by_cases ht : a ∈ T
  · haveI := rise_used W (labels s) ht
    infer_instance
  by_cases h : Disjoint T (labels s)
  · apply e.rise_mono u s T a
    apply z
    rw [labels,Finset.disjoint_insert_right]
    exact ⟨ht,h⟩
  obtain ⟨i, hi, hp⟩ := Finset.not_disjoint_iff.mp h
  exact (overlap_zero W (labels s) (show i ∈ insert a T from mem_insert_of_mem hi) hp).mono _

end Link
end SlotBridge
