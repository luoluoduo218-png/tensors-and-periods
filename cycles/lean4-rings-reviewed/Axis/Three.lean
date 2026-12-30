import Axis.Minimal
import Axis.SingleCut

/-! The three requested conclusions before the final ring proof.
Arbitrary signed unary data. No guards, interpolation, Weil formula
or trace in the hypotheses. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω} (b : Outside n G)

variable (h : ∑ v, L.archWeight v = 1) (w : WideRule S D) (s : Sources S D)
  (X : Div n L M)

include h in
theorem from_active (y : Fin n → Signed G) (hb : Silent D b) (cy : Background.Null D y)
    (u : UnitSections S) (a : ActiveForests S D) :
    Quantitative.EulerData (core S b y).diagram D (normalization S) :=
  from_print b y h hb cy (forest_from_active h u a) (deletion_from_active h u a)

include h w s

theorem rules : ForestRR S D ∧ DeletionRR S D := by
  rcases s with a|t
  · exact ⟨forest_from_active h (unit_higher h w) a,deletion_from_active h (unit_higher h w) a⟩
  · exact t

theorem core_data (y : Fin n → Signed G) (hb : Silent D b) (cy : Background.Null D y) :
    Quantitative.EulerData (core S b y).diagram D (normalization S) := by
  rcases s with a|⟨f,d⟩
  · exact from_active b h y hb cy (unit_higher h w) a
  · exact from_print b y h hb cy f d

theorem widths (u : RimOnly D X b) :
    atAll S X b = χ (core S b X.chord).diagram (adjusted X b) X.rim :=
  direct_width b h (rules h w s).2 X u

theorem equal_poles {N : ℝ} (Y : Div n L N) (u : RimOnly D X b)
    (r : X.rim = Y.rim) (c : X.chord = Y.chord) (a : adjusted X b = adjusted Y b) :
    atAll S X b = atAll S Y b := by
  obtain ⟨hx,hb⟩ := (rim_iff _ _ _).mp u
  have hy : Clean D Y := fun j => by rw [← c]; exact hx j
  rw [widths b h w s X u,widths b h w s Y ((rim_iff _ _ _).mpr ⟨hy,hb⟩),c,r,a]

theorem unary (u : RimOnly D X b) (i : Edge n) (P : L.At M → ℝ) :
    atAll S (Paper.plus X i P) b - atAll S X b =
      normalization S * Paper.mass L M P * matching D X b (univ.erase i) :=
  signed (rules h w s).2 X b i P (breaks b X u i)

theorem forest_case (u : RimOnly D X b) (i : Edge n) (z : D.fourier (X.rim i) = 0) :
    atAll S X b = normalization S * matching D X b univ :=
  direct_forest b (rules h w s).1 X u i z

end AllPairs
end RimEuler
