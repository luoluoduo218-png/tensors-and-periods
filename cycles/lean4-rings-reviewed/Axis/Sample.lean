import Axis.Pulses

/-! A layer with an actual involution and total archimedean weight
one. Both a live and a silent nonzero seam at the same frequency. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


namespace Diagnostic
open Quantitative Quantitative.Example
open Real MeasureTheory

abbrev Two := Multiplicative (Fin 2)

def layer : Level Two where
  Arch := Unit
  conjugation _ := Multiplicative.ofAdd 1
  nontrivial _ := by decide
  involution _ := by decide
  atPrime _ := Unit
  data _ _ := ⟨⊥,1,fun _ _ => 0,fun _ _ => le_rfl⟩
  archWeight _ := 1
  archNN _ := zero_le_one
  primeWeight _ _ := 1
  primeNN _ _ := zero_le_one

theorem normalized : ∑ v, layer.archWeight v = 1 := by simp [layer]

def sample : Spectrum Two Unit where
  dim _ := 1
  freq _ := freq
  rep _ := ⟨⟨fun _ => 1,rfl⟩,fun _ _ => (one_mul _).symm⟩
  adj _ _ := Matrix.conjTranspose_one.symm

def copy (x : Signed Unit) : Signed Two := fun _ => x ()

theorem copied (x : Signed Unit) :
    sample.fourier (copy x) = (Obstruction.node freq).fourier x := by
  ext z i j : 3
  rw [Spectrum.matrix,Spectrum.matrix]
  have dup (g : Two) : sample.signal z i j (copy x) g =
      (Obstruction.node freq).signal z i j x () := rfl
  simp only [dup,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  rw [inv_smul_smul₀ (by positivity),Fintype.sum_unique,Fintype.card_unique,
    Nat.cast_one,inv_one,one_smul]

theorem live_input : sample.fourier (copy nonzero_input) ≠ 0 := by
  rw [copied]
  exact nonempty_packet

theorem quiet_packet : sample.fourier (copy quiet) = 0 := (copied quiet).trans cancellation

theorem copied_mass (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < average Two s hs (copy quiet) := by
  change 0 < (Fintype.card Two:ℝ)⁻¹ * ∑ _ : Two, moment s hs (quiet ())
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]
  exact positive_moment s hs

theorem both_endpoints : 0 < (seam Two).μ (copy quiet) ∧ 0 < (seam Two).ν (copy quiet) :=
  ⟨copied_mass _ _,copied_mass _ _⟩

end Diagnostic

end AllPairs
end RimEuler
