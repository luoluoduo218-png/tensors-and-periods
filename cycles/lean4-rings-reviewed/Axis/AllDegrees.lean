import Axis.Active

/-! Alternating length over all integer degrees (Vol. I L8242–8252).
Vanishing is proved on the actual uncut or single-cut complex before
specializing to the finite window of the existing Euler implementation. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}


variable {C : Type} [Category.{0} C] [Abelian C]
    {B : Type*} [Category B] [Abelian B] {F : C ⥤ B} {K : CochainComplex B ℤ}

def signedLength (l : Length C) (a : FiniteH F K) (j : ℤ) :=
  (-1:ℝ)^j * l.val (a j).small

def alternating (l : Length C) (a : FiniteH F K) := ∑' j, signedLength l a j

theorem complete_sum [F.Faithful] [F.PreservesZeroMorphisms]
    (l : Length C) (a : FiniteH F K) (d : ℕ)
    (b : ∀ j : ℤ, j < 0 ∨ (d:ℤ) ≤ j → IsZero ((H B j).obj K)) :
    HasSum (signedLength l a) (euler l d a) := by
  have g : HasSum (signedLength l a)
      (∑ j ∈ (range d).image (fun i : ℕ => (i : ℤ)), signedLength l a j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have z : IsZero ((H B j).obj K) := b j (by
      by_contra! h
      exact hj (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg h.1⟩))
    have y := z.of_iso (a j).iso
    have t : IsZero (a j).small := by
      rw [IsZero.iff_id_eq_zero]
      apply F.map_injective
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).mp y
    rw [signedLength,l.zero _ t,mul_zero]
  rw [sum_image (Nat.cast_injective (R:=ℤ)).injOn] at g
  simpa only [signedLength,zpow_natCast,euler,alt] using g

variable (Q : Raw n (seam G) L) (X : Div n L M) (q : Stage n L M)

theorem amplitude_stage (j : ℤ) (e : j < 0 ∨ (n:ℤ)+3 < j) :
    IsZero ((H Q.Big j).obj (complex Q.diagram X q)) := by
  cases q with
  | none => exact Q.amplitude _ _ e
  | some p => exact p.bounded X Q _ e

theorem full_sum (a : FiniteH Q.embed (complex Q.diagram X q)) :
    HasSum (signedLength Q.len a) (euler Q.len (n+4) a) :=
  complete_sum _ _ _ fun j hj => amplitude_stage Q X q j (by omega)

theorem alternating_eq (a : FiniteH Q.embed (complex Q.diagram X q)) :
    alternating Q.len a = euler Q.len (n+4) a :=
  (full_sum Q X q a).tsum_eq

end RimEuler
