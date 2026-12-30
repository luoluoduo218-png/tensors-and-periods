import Slots.Lines

/-! Auxiliary categorical checks used only in the negative control. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
namespace SlotBridge.Lines

variable {D : Type*} [Category D] [Abelian D]

theorem complement {A B : D} (f g : A ⟶ B) (r t : B ⟶ A)
    (ft : f ≫ t = 0) (gt : g ≫ t = 𝟙 A) (sum : r ≫ f + t ≫ g = 𝟙 B) :
    IsIso (g ≫ cokernel.π f) := by
  refine ⟨cokernel.desc f t ft,?_,?_⟩
  · rw [assoc,cokernel.π_desc,gt]
  · apply (cancel_epi (cokernel.π f)).mp
    rw [cokernel.π_desc_assoc,← assoc,comp_id]
    have h := congrArg (fun z => z ≫ cokernel.π f) sum
    simpa only [Preadditive.add_comp,assoc,cokernel.condition,comp_zero,zero_add,id_comp] using h

theorem pair_quotient {E : Type*} [Category E] [Abelian E] (F : D ⥤ E) [F.Additive]
    {A B : D} (f g : A ⟶ B) (r t : B ⟶ A)
    (ft : f ≫ t = 0) (gt : g ≫ t = 𝟙 A) (sum : r ≫ f + t ≫ g = 𝟙 B) :
    IsIso (F.map g ≫ cokernel.π (F.map f)) := by
  apply complement _ _ (F.map r) (F.map t)
  · rw [← F.map_comp,ft,F.map_zero]
  · rw [← F.map_comp,gt,F.map_id]
  · rw [← F.map_comp,← F.map_comp,← F.map_add,sum,F.map_id]

theorem inr_iso {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    (z : IsZero ((H D 0).obj X)) (w : IsZero ((H D 1).obj X)) :
    IsIso ((H D 0).map (mappingCone.inr f)) := by
  haveI : IsIso (cokernel.π ((H D 0).map f)) := by
    rw [z.eq_of_src ((H D 0).map f) 0]
    exact cokernel.π_of_zero _ _
  rw [← coneIso_spec f 0 w]
  infer_instance

theorem neg_zero {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    (z : IsZero ((H D (-1)).obj Y)) (m : Mono ((H D 0).map f)) :
    IsZero ((H D (-1)).obj (mappingCone f)) := by
  apply IsZero.of_iso _ (obstruction f (-1) z)
  change IsZero (kernel ((H D 0).map f))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι ((H D 0).map f))).mp
  rw [kernel.ι_of_mono,comp_zero,comp_zero]

theorem top_zero {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    (z : IsZero ((H D 1).obj X)) (e : Epi ((H D 0).map f)) :
    IsZero ((H D 0).obj (mappingCone f)) := by
  haveI := cone_epi f 0 z
  have eq : (H D 0).map (mappingCone.inr f) = 0 := by
    apply (cancel_epi ((H D 0).map f)).mp
    rw [cone_zero,comp_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi ((H D 0).map (mappingCone.inr f))).mp
  rw [eq,zero_comp,zero_comp]

variable {J : Type} [DecidableEq J] (X : Cube J D)

theorem pair_iso (u : X.Upper) (a b : J)
    (meet : IsZero ((H D 0).obj (X.obj (insert a (insert b ∅)))))
    (indep : IsIso ((H D 0).map (X.inc ∅ b) ≫ cokernel.π ((H D 0).map (X.inc ∅ a)))) :
    IsIso ((H D 0).map ((X.cut a).inc ∅ b)) := by
  haveI := inr_iso (X.inc (insert b ∅) a) meet (u _ 1 (by decide))
  have eq := congrArg ((H D 0).map) (X.cut_square (subset_insert b ∅) a)
  rw [Functor.map_comp,Functor.map_comp] at eq
  haveI : IsIso ((H D 0).map (X.inc ∅ b) ≫ (H D 0).map (mappingCone.inr (X.inc ∅ a))) := by
    rw [← coneIso_spec _ 0 (u _ _ (by decide)),← assoc]
    infer_instance
  exact IsIso.of_isIso_fac_left (h := (H D 0).map (X.inc ∅ b) ≫
    (H D 0).map (mappingCone.inr (X.inc ∅ a))) eq

theorem under_pair (u : X.Upper) (a b c : J)
    (ac : IsZero ((H D 0).obj (X.obj (insert a (insert c ∅)))))
    (bc : IsZero ((H D 0).obj (X.obj (insert b (insert c ∅))))) :
    IsIso ((H D 0).map (X.entry (insert c ∅) [b,a])) := by
  haveI := inr_iso (X.inc (insert c ∅) a) ac (u _ 1 (by decide))
  haveI := cone_epi (X.inc (insert b (insert c ∅)) a) 0 (u _ _ (by decide))
  have z : IsZero ((H D 0).obj ((X.cut a).obj (insert b (insert c ∅)))) :=
    IsZero.of_epi ((H D 0).map (mappingCone.inr (X.inc _ a))) bc
  haveI := inr_iso ((X.cut a).inc (insert c ∅) b) z
    (X.upper_total u [a] _ 1 (by decide))
  simp only [Cube.entry,Functor.map_comp,CategoryTheory.Functor.map_id,id_comp,
    Cube.total_cons,Cube.total_nil]
  infer_instance

end SlotBridge.Lines
