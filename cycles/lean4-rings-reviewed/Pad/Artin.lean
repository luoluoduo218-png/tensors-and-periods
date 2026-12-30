import Pad.Interpolation
import ATG.Artin

/-! Cor. 6.5 of the Artin paper implies the part of Vol. I used here.
We use the matrix corollary, including at the central zero. -/
set_option autoImplicit false
noncomputable section
open NumberField ATG.Cycle.Fine.Fields ATG.Cycle.Fine.Fields.Models
namespace Quantitative

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype J] {U : Models K J} (F : Continuation U)

/-- At every critical-line zero, entrywise equality through order m-1. -/
def MatchJets (P f : Test (Gal K)) :=
  ∀ j u, F.Λ j (crit u) = 0 → ∀ l, l < F.mult j u → ∀ i r,
    iteratedDeriv l (fun s : ℂ => artinMatrix (U.rep j) P s i r) (crit u) =
    iteratedDeriv l (fun s : ℂ => artinMatrix (U.rep j) f s i r) (crit u)

/-- Only the interpolation part of the corollary is an input.
No equality of scalar transforms at height zero is assumed. -/
def Artin65 : Prop :=
  ∀ a b c, 0 < a → a < b → 1 ≤ c →
    ∃ k C, Interpolate (MatchJets F) a b c k C

theorem occurrences (P f : Test (Gal K)) :
    SamePacket F.spectrum P f ↔ ∀ j u, F.Λ j (crit u) = 0 →
      artinMatrix (U.rep j) P (crit u) = artinMatrix (U.rep j) f (crit u) := by
  simp only [crit,on_line]
  constructor
  · intro h j u hu
    exact congrFun (show packet F.spectrum P = packet F.spectrum f from h)
      (⟨j,u,⟨0,(F.zero_iff j u).mpr hu⟩⟩ : F.Occurrence)
  · intro h
    exact funext (fun z => h z.1 z.2.1 (F.vanishes z))

theorem values_of_jets (P f : Test (Gal K)) (h : MatchJets F P f) :
    SamePacket F.spectrum P f := by
  apply (occurrences F P f).mpr
  intro j u hu
  ext i r : 2
  simpa only [iteratedDeriv_zero] using h j u hu 0 ((F.zero_iff j u).mpr hu) i r

theorem volume_of_artin (h : Artin65 F) : VolumeI F.spectrum := by
  intro a b c ha ha' hb hc
  obtain ⟨k,C,H⟩ := h a b c ha (ha'.trans hb) hc
  exact ⟨k,C,H.map (values_of_jets F)⟩

end Quantitative
