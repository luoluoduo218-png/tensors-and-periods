import Axis.Gamma
import Axis.Third

/-! Two source statements. Version one is the actual active-diagram
result from the proof of the forest theorem. Version two takes the
stated forest theorem and its published single-deletion consequence.
Both refer to all the available pairs, including auxiliary chords.
No conclusion about an uncut cycle is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
  (R : Complexes n (seam G) L) (D : Spectrum G Ω)

def same (q : Stage n L M) (X Y : Div n L M) : Prop :=
  (∀ i ∉ active q, X.unary i = Y.unary i) ∧
  ∀ s : Side n, ¬ pair s ⊆ active q → side X s = side Y s

/-- L9259–9277 and L9375–9414 with U = V = ∅, k ∈ {0,1}.
No normalization has been specified for the stage. -/
def ActiveForests : Prop :=
  ∀ {m : ℝ} (q : Stage n L m) (X : Div n L m),
    ∃ b : ℝ, ∀ Y : Div n L m, same q X Y →
      Graph.forest (Graph.subgraph (gamma D Y) (active q)) →
      ∃ c : FiniteH R.embed (complex R Y q),
        euler R.len (n+4) c = b * matching D Y (active q)

/-- The unit-width instance b=1 of the book's rectangle normalization. -/
def unitLength := R.len.val ((R.sections 0).obj (rectangle n L 0))

/-- Theorem int:matching L9207–9223. -/
def ForestRR : Prop :=
  ∀ {m : ℝ} (X : Div n L m), Graph.forest (gamma D X) →
    atDiv R X = unitLength R * matching D X univ

def plus (X : Div n L M) (i : Edge n) (P : L.At M → ℝ) : Div n L M where
  unary j v := X.unary j v + if j = i then P v else 0
  rim := X.rim
  chord := X.chord

def mass (L : Level G) (M : ℝ) (P : L.At M → ℝ) :=
  ∑ v, (L.places M).β v * P v

/-- L9459–9477, S = {i}. Even the nonnegative part of this
upstream rule suffices. This is not a statement of polynomial
differences, width invariance or the cycle correction. -/
def DeletionRR : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (i : Edge n) (P : L.At m → ℝ), (∀ v, 0 ≤ P v) →
    Graph.forest (Graph.subgraph (gamma D X) (univ.erase i)) →
    atDiv R (plus X i P) - atDiv R X =
      unitLength R * mass L m P * matching D X (univ.erase i)

variable {R D}

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem frozen {q : Stage n L M} {X Y : Div n L M} (f : fixed q X Y) :
    same q X Y := by
  cases q with
  | none => simp [same,active]
  | some p =>
    obtain ⟨a,b,c⟩ := f
    constructor
    · simpa [active] using a
    · rintro (e|j) he
      · rw [active,rim_pair] at he
        apply c e
        by_contra free
        exact he fun k hk => mem_erase.mpr ⟨fun h => free (h ▸ hk),mem_univ _⟩
      · exact congrFun b j

theorem active_source (H : ActiveForests R D) : ActiveRR R D := by
  intro m q X _
  obtain ⟨b,t⟩ := H q X
  refine ⟨b,?_⟩
  intro Y f c g
  obtain ⟨a,v⟩ := t Y (frozen f) ((forest_iff D Y c _).mpr g)
  rw [match_eq D Y c] at v
  exact ⟨a,v⟩

theorem from_active (H : ActiveForests R D) (h : ∑ v, L.archWeight v = 1)
    (inert : Inertia R D) : Quantitative.EulerData R D (unitLength R) :=
  third_gap (active_source H) h inert

end Paper

end RimEuler
