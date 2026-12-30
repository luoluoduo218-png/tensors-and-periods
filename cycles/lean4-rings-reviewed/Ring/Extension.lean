import Ring.Inflate
import Ring.Tower
import Conv.Exhaust
/-! Extension by zero, with indexing by actual zero orders. The old
function germs and a coherent choice of models are the only spectral
identifications supplied. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] [Fintype I] {V : Models E I} {B : Models.Continuation V}
    {π : Gal E →* Gal K}

namespace OldTypes
open ATG.Spectral Matrix
variable (d : OldTypes π F B)

theorem new_zero (z : B.Occurrence) (hz : z ∉ Set.range d.occurs)
    (p : Signed (Gal K)) : B.spectrum.fourier (liftSigned π p) z = 0 :=
  new_occurrence_zero U V π d.index d.dim d.model B z (mt (d.range_iff z).mpr hz) p

theorem reindex {R : Type} [AddCommMonoid R] [TopologicalSpace R]
    (f : B.Occurrence → R) (g : F.Occurrence → R)
    (old : ∀ z, f (d.occurs z) = g z) (new : ∀ z, z ∉ Set.range d.occurs → f z = 0) :
    (∑' z, f z) = ∑' z, g z := by
  have sub : Function.support f ⊆ Set.range d.occurs :=
    fun z h => by_contra (fun e => h (new z e))
  rw [← d.occurs.injective.tsum_eq sub]
  simp_rw [old]

variable (hπ : Function.Surjective π)
include d hπ
theorem sameWeil : SameWeil π F.spectrum B.spectrum := by
  intro x
  unfold quadratic
  congr 1
  apply d.reindex
  · intro z
    rw [d.old_hs hπ]
  · intro z hz
    rw [d.new_zero z hz]
    simp [hs]

omit d hπ in
private theorem pair_eq {r s : ℕ} {x y : Mat r} {a b : Mat s}
    (e : r = s) (h : HEq x a) (i : HEq y b) :
    (xᴴ * y).trace = (aᴴ * b).trace := by
  subst s
  rw [eq_of_heq h,eq_of_heq i]

theorem trace_term (x : Edge n → Signed (Gal K)) (z : F.Occurrence) :
    complexTerm B.spectrum (fun i => liftSigned π (x i)) (d.occurs z) =
    complexTerm F.spectrum x z := by
  rw [complexTerm,complexTerm,path_trace B.spectrum (fun i : Edge n => liftSigned π (x i)),path_trace,path_lift π hπ]
  exact pair_eq (d.dim z.1) (d.old_fourier hπ _ _) (d.old_fourier hπ _ _)

theorem trace_complex (x : Edge n → Signed (Gal K)) :
    complexTrace B.spectrum (fun i => liftSigned π (x i)) = complexTrace F.spectrum x := by
  apply d.reindex _ _ (d.trace_term hπ x)
  intro z hz
  rw [complexTerm,path_trace B.spectrum (fun i : Edge n => liftSigned π (x i)),d.new_zero z hz,conjTranspose_zero,zero_mul,trace_zero]

end OldTypes
end RingPaper
