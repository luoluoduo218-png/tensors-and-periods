import Axis.Reference

/-! Reduction to the earlier EulerData type. The resulting diagram
is computed from S and the actual off-rim profiles. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable (S : System n L) (b : Outside n G) (y : Fin n → Signed G)

abbrev core := Background.pull y (pull S b)

def clear (X : Div n L M) := Background.clearChords (restore b X)

theorem read_complex (X : Div n L M) :
    (core S b X.chord).R (L.atBand M (clear b X)) = S.R b (L.atBand M X) := by
  change (pull S b).R (Rebase.send X.chord (chordCharge X.chord)
      (L.atBand M (Background.clearChords (restore b X)))) = _
  rw [Rebase.at_band,show Rebase.put X.chord (chordCharge X.chord)
      (Background.clearChords (restore b X)) = restore b X from Background.back _]
  change S.R b (Rebase.send (0 : Fin n → Signed G) (fee b) (L.atBand M (restore b X))) = _
  rw [Rebase.at_band,show Rebase.put 0 (fee b) (restore b X) = X from back b X]

theorem read_euler (X : Div n L M) :
    atDiv (core S b X.chord).diagram (clear b X) = atAll S X b := by
  rw [core,clear,Background.at_pull,
    show Background.put X.chord (Background.clearChords (restore b X)) =
      restore b X from Background.back _,reference,back]

theorem read_width (h : ∑ v, L.archWeight v = 1) (X : Div n L M) :
    fullWidth L M (clear b X) = full X b := by
  rw [← width_full (X:=clear b X) rfl,
    ← Background.keep_width X.chord h,clear,
    show Background.put X.chord (Background.clearChords (restore b X)) =
      restore b X from Background.back _,width_restore _ h]

variable {S} {D : Spectrum G Ω} (h : ∑ v, L.archWeight v = 1)
    (w : WideRule S D) (hb : Silent D b) (cy : Background.Null D y)

include h w hb cy in
theorem core_inertia : Inertia (core S b y).diagram D :=
  Background.inertia y _ cy h (inertia S b hb h w)

variable [MeasurableSpace G] [MeasurableSingletonClass G] (s : Sources S D)
include h w hb cy s

theorem via_reindex :
    Quantitative.EulerData (core S b y).diagram D (normalization S) := by
  have r := restricted b hb h w s
  have e := Background.transported y cy h (pull S b) (inertia S b hb h w) r
  rw [common b hb h w s] at e
  exact e


end AllPairs
end RimEuler
