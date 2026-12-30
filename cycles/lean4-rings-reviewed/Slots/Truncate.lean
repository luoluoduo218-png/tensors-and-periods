import Slots.Cone
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.SingleHomology

/-!
Natural maps K ← τ≤0 K → A[0] for any specified H⁰(K) ≅ A.
When K has no positive cohomology the left leg is a quasi-isomorphism.
The right leg then is one precisely when negative cohomology vanishes.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits HomologicalComplex
namespace SlotBridge.Truncate

variable {D : Type*} [Category D] [Abelian D]

abbrev atZero (D : Type*) [Category D] [Abelian D] :=
  HomologicalComplex.single D (ComplexShape.up ℤ) 0

abbrev identify (A : D) : (H D 0).obj ((atZero D).obj A) ≅ A :=
  singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A

abbrev τ (K : CochainComplex D ℤ) := CochainComplex.truncLE K 0
abbrev left (K : CochainComplex D ℤ) := CochainComplex.ιTruncLE K 0
abbrev map {K L : CochainComplex D ℤ} (f : K ⟶ L) := CochainComplex.truncLEMap f 0

variable (K : CochainComplex D ℤ) {A B : D}

theorem left_quasi (pos : ∀ j : ℤ, 0 < j → IsZero ((H D j).obj K)) :
    QuasiIso (left K) := by
  rw [left,CochainComplex.quasiIso_ιTruncLE_iff,CochainComplex.isLE_iff]
  exact fun j hj => (exactAt_iff_isZero_homology K j).mpr (pos j hj)

theorem stop : (τ K).d 0 1 = 0 :=
  (CochainComplex.isZero_of_isStrictlyLE (τ K) 0 1 (by decide)).eq_of_tgt _ _

def factor (f : (H D 0).obj (τ K) ⟶ A) : τ K ⟶ (atZero D).obj A :=
  mkHomToSingle ((τ K).pOpcycles 0 ≫ ((τ K).isoHomologyι 0 1 (by simp) (stop K)).inv ≫ f)
    (fun i _ => by rw [d_pOpcycles_assoc,zero_comp])

theorem component (g : τ K ⟶ (atZero D).obj A) :
    (τ K).homologyπ 0 ≫ (H D 0).map g ≫ (identify A).hom =
    (τ K).iCycles 0 ≫ g.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 A).hom := by
  change (τ K).homologyπ 0 ≫ homologyMap g 0 ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).hom = _
  rw [homologyπ_naturality_assoc,homologyπ_singleObjHomologySelfIso_hom,
    singleObjCyclesSelfIso_hom,cyclesMap_i_assoc]

theorem ext (f g : τ K ⟶ (atZero D).obj A)
    (h : (H D 0).map f ≫ (identify A).hom = (H D 0).map g ≫ (identify A).hom) : f = g := by
  have z := (component K f).symm.trans
    ((congrArg (fun m => (τ K).homologyπ 0 ≫ m) h).trans (component K g))
  haveI := (τ K).isIso_iCycles 0 1 (by simp) (stop K)
  exact to_single_hom_ext ((cancel_mono _).mp ((cancel_epi _).mp z))

@[reassoc]
theorem factor_spec (f : (H D 0).obj (τ K) ⟶ A) :
    (H D 0).map (factor K f) ≫ (identify A).hom = f := by
  apply (cancel_epi ((τ K).homologyπ 0)).mp
  rw [component,factor,mkHomToSingle_f,assoc,assoc,assoc,Iso.inv_hom_id,comp_id,
    ← assoc,← homology_π_ι,assoc,isoHomologyι_hom_inv_id_assoc]

def right (e : (H D 0).obj K ≅ A) : τ K ⟶ (atZero D).obj A :=
  factor K ((H D 0).map (left K) ≫ e.hom)

@[reassoc]
theorem right_spec (e : (H D 0).obj K ≅ A) :
    (H D 0).map (right K e) ≫ (identify A).hom =
      (H D 0).map (left K) ≫ e.hom :=
  factor_spec _ _

theorem natural {L : CochainComplex D ℤ} (f : K ⟶ L) (g : A ⟶ B)
    (e : (H D 0).obj K ≅ A) (d : (H D 0).obj L ≅ B)
    (c : (H D 0).map f ≫ d.hom = e.hom ≫ g) :
    map f ≫ right L d = right K e ≫ (atZero D).map g := by
  have n : (H D 0).map ((atZero D).map g) ≫ (identify B).hom = (identify A).hom ≫ g :=
    singleObjHomologySelfIso_hom_naturality _ _ g
  apply ext
  rw [Functor.map_comp,Functor.map_comp,assoc,assoc,right_spec,n,right_spec_assoc,← assoc,
    ← Functor.map_comp,show map f ≫ left L = left K ≫ f from
      CochainComplex.ιTruncLE_naturality _ _,Functor.map_comp,assoc,c]

theorem right_quasi_iff (e : (H D 0).obj K ≅ A)
    (pos : ∀ j : ℤ, 0 < j → IsZero ((H D j).obj K)) :
    QuasiIso (right K e) ↔ ∀ j : ℤ, j < 0 → IsZero ((H D j).obj K) := by
  haveI := left_quasi K pos
  have test (j : ℤ) (h : j ≠ 0) :
      QuasiIsoAt (right K e) j ↔ IsZero ((H D j).obj K) := by
    rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ h),
      exactAt_iff_of_quasiIsoAt (left K), exactAt_iff_isZero_homology]
    rfl
  rw [quasiIso_iff]
  constructor
  · exact fun q j hj => (test j hj.ne).mp (q j)
  · intro neg j
    rcases lt_trichotomy j 0 with h|rfl|h
    · exact (test j h.ne).mpr (neg j h)
    · rw [quasiIsoAt_iff_isIso_homologyMap]
      haveI : IsIso ((H D 0).map (left K)) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).mp (inferInstance : QuasiIsoAt (left K) 0)
      exact IsIso.of_isIso_fac_right (right_spec K e)
    · exact (test j h.ne').mpr (pos j h)

end SlotBridge.Truncate
