import Conv.Lift
import Conv.NewTypes
/-! Compare the old irreducibles in coordinated bases. Equality of the
germs of the completed functions suffices, even at multiple zeros. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

variable {E I : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] [Fintype I] {V : Models E I} {B : Models.Continuation V}
    {π : Gal E →* Gal K}

structure OldTypes (π : Gal E →* Gal K) (F : Models.Continuation U)
    (B : Models.Continuation V) where
  index : J ↪ I
  dim : ∀ j, V.dim (index j) = U.dim j
  model : ∀ j, HEq (V.rep (index j)) ((U.rep j).comp π)
  germs : ∀ j t, Filter.EventuallyEq (nhds (Models.crit t)) (F.Λ j) (B.Λ (index j))

namespace OldTypes
open ATG.Spectral
variable (d : OldTypes π F B)

theorem order (j : J) (t : ℝ) : F.mult j t = B.mult (d.index j) t := by
  unfold Models.Continuation.mult
  exact congrArg ENat.toNat ((F.line j t).order_congr (d.germs j t)).symm

def occurs : F.Occurrence ↪ B.Occurrence :=
  Function.Embedding.sigmaMap d.index (fun j =>
    Function.Embedding.sigmaMap (Function.Embedding.refl ℝ)
      (fun t => (finCongr (d.order j t)).toEmbedding))

theorem range_iff (z : B.Occurrence) : z ∈ Set.range d.occurs ↔ z.1 ∈ Set.range d.index := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  · rcases z with ⟨i,t,k⟩
    rintro ⟨j,e⟩
    change d.index j = i at e
    subst i
    exact ⟨⟨j,t,(finCongr (d.order j t)).symm k⟩,congrArg
      (fun l => (⟨d.index j,t,l⟩ : B.Occurrence)) ((finCongr (d.order j t)).apply_symm_apply k)⟩

theorem old_fourier (hπ : Function.Surjective π) (x : Signed (Gal K)) (z : F.Occurrence) :
    HEq (B.spectrum.fourier (liftSigned π x) (d.occurs z)) (F.spectrum.fourier x z) :=
  fourier_lift π hπ _ _ _ _ (d.dim z.1) rfl (d.model z.1) _

private theorem hs_eq {r s : ℕ} {x : Mat r} {y : Mat s} (e : r = s) (h : HEq x y) :
    hs x = hs y := by
  subst s
  rw [eq_of_heq h]

theorem old_hs (hπ : Function.Surjective π) (x : Signed (Gal K)) (z : F.Occurrence) :
    hs (B.spectrum.fourier (liftSigned π x) (d.occurs z)) = hs (F.spectrum.fourier x z) :=
  hs_eq (d.dim z.1) (d.old_fourier hπ x z)

end OldTypes
end RingPaper
