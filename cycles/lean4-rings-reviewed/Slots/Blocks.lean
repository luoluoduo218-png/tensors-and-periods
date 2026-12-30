import Slots.Mask

/-! The four differential blocks of each cone, on arbitrary subset
summands of the remaining cuts. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
namespace SlotBridge.Mask
variable {J : Type} [DecidableEq J] {s : List J} {D : Type*} [Category D] [Abelian D]
    (X : Cube J D)

@[reassoc]
theorem natural (m : Mask s) {T U : Finset J} (h : T ⊆ U) (j : ℤ) :
    m.into X U j ≫ ((X.total s).up h).f j =
      (X.up (m.monotone h)).f (m.index j) ≫ m.into X T j := by
  induction m generalizing T U j with
  | nil => simp [Cube.total,into,index,block,loc]
  | @off a s m ih =>
    rw [into,assoc,into]
    have q := HomologicalComplex.congr_hom ((X.total s).cut_square h a) j
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f] at q
    erw [q,← assoc,ih,assoc]
    rfl
  | @on a s m ih =>
    have aux :
        (mappingCone.inl ((X.total s).inc U a)).v (j+1) j (by omega) ≫
          (((X.total s).cut a).up h).f j =
        ((X.total s).up (insert_subset_insert a h)).f (j+1) ≫
          (mappingCone.inl ((X.total s).inc T a)).v (j+1) j (by omega) := by
      simp [Cube.cut,mappingCone.map]
    rw [into,assoc,into]
    erw [aux,← assoc,ih,assoc]
    rfl

def d (m r : Mask s) (T : Finset J) (j : ℤ) :=
  m.into X T j ≫ (X.K s T).d j (j+1) ≫ r.out X T (j+1)

variable (a : J) (m r : Mask s) (T : Finset J) (j : ℤ)

theorem d00 : d X (off a m) (off a r) T j = d X m r T j := by
  simp [d,into,out,Cube.K,Cube.total_cons,Cube.cut,mappingCone.inr_f_d_assoc]

theorem d01 : d X (off a m) (on a r) T j = 0 := by
  simp [d,into,out,Cube.K,Cube.total_cons,Cube.cut,mappingCone.inr_f_d_assoc]

theorem d11 : d X (on a m) (on a r) T j = -d X m r (insert a T) (j+1) := by
  have e := mappingCone.inl_v_d_assoc (Z:=r.block X (insert a T) (j+1+1)) ((X.total s).inc T a)
    (j+1) j (j+1+1) (by omega) (by omega)
  simp [d,into,out,Cube.K,Cube.total_cons,Cube.cut,e,Preadditive.sub_comp,
    Preadditive.comp_neg,Preadditive.neg_comp]

theorem d10 : d X (on a m) (off a r) T j =
    m.into X (insert a T) (j+1) ≫ ((X.total s).inc T a).f (j+1) ≫ r.out X T (j+1) := by
  have e := mappingCone.inl_v_d_assoc (Z:=r.block X T (j+1)) ((X.total s).inc T a)
    (j+1) j (j+1+1) (by omega) (by omega)
  simp [d,into,out,Cube.K,Cube.total_cons,Cube.cut,e,Preadditive.sub_comp]

theorem delete_head : d X (on a m) (off a m) T j =
    (X.up (m.monotone (subset_insert a T))).f (m.index (j+1)) := by
  rw [d10,Cube.inc,natural_assoc,diagonal,comp_id]

theorem delete_wrong (h : m ≠ r) : d X (on a m) (off a r) T j = 0 := by
  rw [d10,Cube.inc,natural_assoc,orthogonal _ _ _ _ _ h,comp_zero]

end SlotBridge.Mask
