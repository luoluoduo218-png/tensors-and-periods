import Axis.AllDegrees
import Axis.Global
import Axis.Induced

/-! Literal all-degree and acyclicity forms of the volume's two
permitted sources. The erasure uses Mathlib's smaller vertex type.
All weights and transforms refer to the complete divisor. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable (S : System n L)

def term (X : Div n L M) (b : Outside n G) :=
  signedLength S.len (reps (restrict S b).diagram (L.atBand M X))

theorem has_value (X : Div n L M) (b : Outside n G) :
    HasSum (term S X b) (atAll S X b) :=
  full_sum (restrict S b) X none (reps (restrict S b).diagram (L.atBand M X))

theorem has_delta (X : Div n L M) (b : Outside n G) (i : Edge n) (P : L.At M → ℝ) :
    HasSum (fun j => term S (Paper.plus X i P) b j - term S X b j)
      (atAll S (Paper.plus X i P) b - atAll S X b) :=
  (has_value S _ b).sub (has_value S X b)

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω)

def ForestTheorem : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (b : Outside n G),
    (Graph.asGraph (gamma D X b)).IsAcyclic →
    HasSum (term S X b) (normalization S * matching D X b univ)

def EffectiveTheorem : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (b : Outside n G) (i : Edge n) (P : L.At m → ℝ),
    (∀ v, 0 ≤ P v) →
    ((Graph.asGraph (gamma D X b)).induce (↑(univ.erase i) : Set (Edge n))).IsAcyclic →
    HasSum (fun j => term S (Paper.plus X i P) b j - term S X b j)
      (normalization S * Paper.mass L m P * matching D X b (univ.erase i))

def ActiveTheorem : Prop :=
  ∀ {m : ℝ} (q : Stage n L m) (X : Div n L m) (b : Outside n G),
    ∃ r : ℝ, ∀ (Y : Div n L m) (c : Outside n G), same q X b Y c →
      ((Graph.asGraph (gamma D Y c)).induce (active q : Set (Edge n))).IsAcyclic →
      ∃ a : FiniteH S.embed (complex (restrict S c).diagram Y q),
        HasSum (signedLength S.len a) (r * matching D Y c (active q))

omit [MeasurableSingletonClass G] in
theorem forest_iff : ForestTheorem S D ↔ ForestRR S D := by
  constructor
  · exact fun a _ X b g => (has_value S X b).unique (a X b (Graph.leaf_acyclic g))
  · intro f m X b g
    rw [← f X b ((Graph.criterion (graph_simple _ _ _)).mpr g)]
    exact has_value S X b

omit [MeasurableSingletonClass G] in
theorem effective_iff : EffectiveTheorem S D ↔ DeletionRR S D := by
  constructor
  · exact fun a _ X b i P hp g => (has_delta S X b i P).unique
      (a X b i P hp ((Graph.subcriterion _ _ (graph_simple _ _ _)).mp g))
  · intro a m X b i P hp g
    rw [← a X b i P hp ((Graph.subcriterion _ _ (graph_simple _ _ _)).mpr g)]
    exact has_delta S X b i P

omit [MeasurableSingletonClass G] in
theorem active_iff_full : ActiveTheorem S D ↔ ActiveForests S D := by
  constructor
  · intro t m q X b
    obtain ⟨r,e⟩ := t q X b
    refine ⟨r,?_⟩
    intro Y c p g
    obtain ⟨a,w⟩ := e Y c p ((Graph.subcriterion _ _ (graph_simple _ _ _)).mp g)
    exact ⟨a,(full_sum (restrict S c) Y q a).unique w⟩
  · intro t m q X b
    obtain ⟨r,e⟩ := t q X b
    refine ⟨r,?_⟩
    intro Y c p g
    obtain ⟨a,w⟩ := e Y c p ((Graph.subcriterion _ _ (graph_simple _ _ _)).mpr g)
    exact ⟨a,by rw [← w]; exact full_sum (restrict S c) Y q a⟩

end AllPairs
end RimEuler
