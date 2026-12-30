import Slots.Signs
import Slots.Grid

/-! Identification with a biproduct indexed by all subsets of
positions and the exact arithmetic corner attached to each subset. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Mask
open scoped Classical
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {J : Type} {s : List J}

def bits : {s : List J} → Mask s → Fin s.length → Bool
  | _, .nil => Fin.elim0
  | _, .off _ m => Fin.cases false (bits m)
  | _, .on _ m => Fin.cases true (bits m)

def ofBits : (s : List J) → (Fin s.length → Bool) → Mask s
  | [], _ => .nil
  | a::s, w =>
    if w (0 : Fin (s.length + 1)) then .on a (ofBits s (fun i => w i.succ))
      else .off a (ofBits s (fun i => w i.succ))

theorem from_bits (m : Mask s) : ofBits s (bits m) = m := by
  induction m <;> simp [ofBits,bits, *]

theorem to_bits (w : Fin s.length → Bool) : bits (ofBits s w) = w := by
  induction s with
  | nil => funext i; exact Fin.elim0 i
  | cons a s ih =>
    funext i
    induction i using Fin.cases <;> cases h : w (0 : Fin (s.length + 1)) <;> simp [ofBits,h,bits,ih]

def subsets (s : List J) : Mask s ≃ (Fin s.length → Bool) :=
  ⟨bits,ofBits s,from_bits,to_bits⟩

instance finite (s : List J) : Fintype (Mask s) :=
  Fintype.ofEquiv _ (subsets s).symm

theorem size (s : List J) : Fintype.card (Mask s) = 2 ^ s.length := by
  rw [Fintype.card_congr (subsets s),Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem count_pos (m : Mask s) : m.count = (univ.filter (fun i => m.bits i = true)).card := by
  have e : m.count = ∑ i, if m.bits i = true then 1 else 0 := by
    induction m with
    | nil => simp [count]
    | off a m ih => erw [Fin.sum_univ_succ]; simp [bits,count,ih]
    | on a m ih => erw [Fin.sum_univ_succ]; simp [bits,count,ih,add_comm]
  simpa only [Finset.sum_boole,Nat.cast_id] using e

variable [DecidableEq J]

theorem loc_le (m : Mask s) : m.loc ∅ ⊆ Link.labels s := by
  induction m with
  | nil => exact Subset.rfl
  | off a m ih => exact ih.trans (subset_insert _ _)
  | on a m ih =>
    rw [loc,m.union,Link.labels]
    simpa using insert_subset_insert a ih

theorem card_loc (m : Mask s) (nd : s.Nodup) : (m.loc ∅).card = m.count := by
  induction m with
  | nil => rfl
  | off a m ih => exact ih (List.nodup_cons.mp nd).2
  | on a m ih =>
    have fresh : a ∉ m.loc ∅ := by
      intro h
      apply (List.nodup_cons.mp nd).1
      simpa [Link.labels_eq] using m.loc_le h
    rw [loc,m.union,count,← ih (List.nodup_cons.mp nd).2]
    simpa using card_insert_of_not_mem fresh

variable {D : Type*} [Category D] [Abelian D] (X : Cube J D)
    (s : List J) (T : Finset J) (j : ℤ)

abbrev pieces (m : Mask s) := m.block X T j

theorem into_lift (m : Mask s) :
    m.into X T j ≫ biproduct.lift (f:=pieces X s T j) (fun r => r.out X T j) =
      biproduct.ι (pieces X s T j) m := by
  classical
  apply biproduct.hom_ext
  intro r
  rw [assoc,biproduct.lift_π,biproduct.ι_π]
  by_cases h : m = r
  · subst r; simp [diagonal]
  rw [dif_neg h,orthogonal X m r T j h]

/-- Degree-by-degree direct sum. The actual differential in these
components is exactly Mask.d, computed in Slots.Signs. -/
def directSum :
    (⨁ (pieces X s T j)) ≅ (X.K s T).X j where
  hom := biproduct.desc (f:=pieces X s T j) (fun m => m.into X T j)
  inv := biproduct.lift (f:=pieces X s T j) (fun m => m.out X T j)
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro m
    rw [biproduct.ι_desc_assoc,into_lift,comp_id]
  inv_hom_id := by
    apply ext_from X T j
    intro m
    rw [← assoc,into_lift,biproduct.ι_desc,comp_id]

theorem matrix (m r : Mask s) :
    biproduct.ι (pieces X s T j) m ≫ (directSum X s T j).hom ≫
      (X.K s T).d j (j+1) ≫ (directSum X s T (j+1)).inv ≫
      biproduct.π (pieces X s T (j+1)) r = d X m r T j := by
  simp only [directSum,biproduct.ι_desc_assoc,biproduct.lift_π,d]

end SlotBridge.Mask

namespace SlotBridge.Board
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {n : ℕ} {A : Seam S G} {L : Level G} {M : ℝ} (Q : Board n A (L.At M))
    (R : Complexes n A L)

theorem summand_exact {s : List (Tag n)} (m : Mask s) (T : Finset (Tag n))
    (clean : Disjoint T (Link.labels s)) (j : ℤ) :
    m.block (Q.chain R) T j =
    (R.R (L.atBand M (Q.subtract (Q.corner T) (m.loc ∅)))).X (j + m.count) := by
  change (R.R (L.atBand M (Q.corner (m.loc T)))).X (m.index j) = _
  rw [m.union T, Q.summand _ _ (clean.mono_right m.loc_le),m.degree]

end SlotBridge.Board
