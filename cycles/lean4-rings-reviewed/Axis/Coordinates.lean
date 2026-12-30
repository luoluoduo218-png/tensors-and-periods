import Axis.Reduction
import Axis.Residual

/-! The normal form used by EulerData is a canonical coordinate
choice in the full system. Equality of Euler values at this stage
is definitional or follows from equality of complexes. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (b : Outside n G) (X : Div n L M)

theorem value_identity (u : RimOnly D X b) :
    matching D X b univ = Quantitative.intrinsic D (adjusted X b) X.rim := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  rw [matching,graph_restrict D X b t,price_restrict D X b t,Paper.gamma_eq D X c,
    Graph.pair_sum]
  have a : (fun i => Paper.price D X (ends i)) = energy D X.rim := by
    funext i
    rw [← rim_pair,Paper.pair_price]
    rfl
  rw [a,written]


theorem breaks (u : RimOnly D X b) (i : Edge n) :
    Graph.forest (Graph.subgraph (gamma D X b) (univ.erase i)) := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  rw [graph_restrict D X b t]
  exact Paper.breaks_at c i

theorem missing (u : RimOnly D X b) (i : Edge n) (z : D.fourier (X.rim i) = 0) :
    Graph.forest (gamma D X b) := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  rw [graph_restrict D X b t,Paper.gamma_eq D _ c,Graph.as_pairs]
  exact forest_of_miss (i:=i) fun he => (live D X.rim _).mp he z

variable (y : Fin n → Signed G) (m : ℝ) (v : Edge n → ℝ) (x : Edge n → Signed G)

def canonical := put b (Background.put y (realize L m v x 0))

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem canonical_chords : (canonical (L:=L) b y m v x).chord = y := by
  simp [canonical,put,Background.put,Rebase.put,realize]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem on_rim (hb : Silent D b) (cy : Background.Null D y) :
    RimOnly D (canonical (L:=L) b y m v x) b := by
  apply (rim_iff _ _ _).mpr
  refine ⟨fun j => ?_,hb⟩
  rw [canonical_chords]
  exact cy _

theorem width_canonical (h : ∑ z, L.archWeight z = 1) :
    adjusted (canonical (L:=L) b y m v x) b = v := by
  rw [widths_eq,canonical,read b h,Background.keep_width y h,realizes h]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem canonical_value :
    atAll S (canonical b y m v x) b = χ (core S b y).diagram v x := by
  rw [canonical,← reference,← Background.at_pull,to_normal]

theorem canonical_defect (hb : Silent D b) (cy : Background.Null D y)
    (h : ∑ z, L.archWeight z = 1) :
    defect S D (canonical b y m v x) b =
      χ (core S b y).diagram v x - normalization S * Quantitative.intrinsic D v x := by
  rw [defect,canonical_value,value_identity _ _ (on_rim b y m v x hb cy),width_canonical _ _ _ _ _ h]
  rfl

end AllPairs
end RimEuler
