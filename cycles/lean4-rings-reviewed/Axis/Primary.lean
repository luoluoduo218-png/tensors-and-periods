import Axis.Three
import Axis.Volume

/-! Third gap, with the statements on all integer degrees. Sections
§§2–3 of the manuscript need only the published forest and effective
single-deletion results, in addition to the raw complex and weights. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (h : ∑ v, L.archWeight v = 1) (f : ForestTheorem S D) (d : EffectiveTheorem S D)
    (X : Div n L M) (b : Outside n G) (u : RimOnly D X b)

include h d u in
theorem original_width :
    HasSum (term S X b)
      (χ (core S b X.chord).diagram (globalWidth (L.atBand M X) b) X.rim) := by
  rw [global_at,← direct_width b h ((effective_iff _ _).mp d) X u]
  exact has_value _ _ _

include d in
theorem original_unary (i : Edge n) (P : L.At M → ℝ)
    (g : ((Graph.asGraph (gamma D X b)).induce (↑(univ.erase i) : Set (Edge n))).IsAcyclic) :
    HasSum (fun j => term S (Paper.plus X i P) b j - term S X b j)
      (normalization S * Paper.mass L M P * matching D X b (univ.erase i)) := by
  rw [← signed ((effective_iff _ _).mp d) _ _ _ _
    ((Graph.subcriterion _ _ (graph_simple _ _ _)).mpr g)]
  exact has_delta _ _ _ _ _

include d u in
theorem equation_four (i : Edge n) (P : L.At M → ℝ) :
    HasSum (fun j => term S (Paper.plus X i P) b j - term S X b j)
      (normalization S * Paper.mass L M P * matching D X b (univ.erase i)) :=
  original_unary d X b i P ((Graph.subcriterion _ _ (graph_simple _ _ _)).mp (breaks b X u i))

include f u in
theorem original_forest (i : Edge n) (z : D.fourier (X.rim i) = 0) :
    HasSum (term S X b) (normalization S * matching D X b univ) :=
  f X b (Graph.leaf_acyclic (missing b X u i z))

include h f d u in
theorem third : Quantitative.EulerData (core S b X.chord).diagram D (normalization S) := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  exact from_print b _ h t c ((forest_iff _ _).mp f) ((effective_iff _ _).mp d)

include h u in
theorem third_by_cone (k : UnitSections S) (a : ActiveTheorem S D) :
    Quantitative.EulerData (core S b X.chord).diagram D (normalization S) := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  exact from_active b h _ t c k ((active_iff_full _ _).mp a)

include d h u in
theorem cross_band {m : ℝ} (Y : Div n L m) (r : X.rim = Y.rim) (c : X.chord = Y.chord) :
    defect S D X b = defect S D Y b := by
  obtain ⟨cy,t⟩ := (rim_iff _ _ _).mp u
  have hy : Clean D Y := fun j => by rw [← c]; exact cy j
  have dy := (rim_iff _ _ _).mpr ⟨hy,t⟩
  have e (a : ℝ) (V : Div n L a) (p : RimOnly D V b) :
      defect S D V b =
        χ (core S b V.chord).diagram 0 V.rim - normalization S * Quantitative.intrinsic D 0 V.rim := by
    have z := independent ((effective_iff _ _).mp d) V b (Y:=canonical b V.chord a 0 V.rim)
      rfl (canonical_chords _ _ _ _ _).symm (fun i _ => breaks b V p i)
    rw [← z,canonical_defect b V.chord a _ _ t ((rim_iff _ _ _).mp p).1 h]
  rw [e M X u,e m Y dy,r,c]

end AllPairs
end RimEuler
