import Axis.OutsideGraph
import Axis.Normalization

/-! Both source routes, now literally on one signed seam for each
pair of axes. The printed route uses the same unit rectangle even
when the fixed exterior profiles change. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

def same (q : Stage n L M) (X : Div n L M) (b : Outside n G) (Y : Div n L M) (c : Outside n G) :=
  (∀ i ∉ active q, X.unary i = Y.unary i) ∧
  ∀ e, ¬ key e ⊆ active q → parts X b e = parts Y c e

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (S : System n L) (D : Spectrum G Ω)

def ActiveForests : Prop :=
  ∀ {m : ℝ} (q : Stage n L m) (X : Div n L m) (b : Outside n G),
    ∃ r : ℝ, ∀ (Y : Div n L m) (c : Outside n G), same q X b Y c →
      Graph.forest (Graph.subgraph (gamma D Y c) (active q)) →
      ∃ a : FiniteH S.embed (complex (restrict S c).diagram Y q),
        euler S.len (n+4) a = r * matching D Y c (active q)

def ForestRR : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (b : Outside n G), Graph.forest (gamma D X b) →
    atAll S X b = normalization S * matching D X b univ

def DeletionRR : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (b : Outside n G) (i : Edge n) (P : L.At m → ℝ),
    (∀ v, 0 ≤ P v) → Graph.forest (Graph.subgraph (gamma D X b) (univ.erase i)) →
    atAll S (Paper.plus X i P) b - atAll S X b =
      normalization S * Paper.mass L m P * matching D X b (univ.erase i)

def Sources := ActiveForests S D ∨ (ForestRR S D ∧ DeletionRR S D)

variable {S D} (b : Outside n G) (hb : Silent D b) (h : ∑ v, L.archWeight v = 1)

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem unchanged {q : Stage n L M} {X Y : Div n L M} (f : Paper.same q X Y) :
    same q (put b X) b (put b Y) b := by
  have g := Rebase.put_same 0 (fee b) q f
  refine ⟨g.1,?_⟩
  rintro (s|a) he
  · exact g.2 s he
  · rfl

include hb h

theorem active_chart (a : ActiveForests S D) : Paper.ActiveForests (pull S b).diagram D := by
  intro m q X
  obtain ⟨r,v⟩ := a q (put b X) b
  refine ⟨r,fun Y f t => ?_⟩
  have p := v (put b Y) b (unchanged b f)
  rw [actual_graph b hb,actual_matching b hb h] at p
  exact (Rebase.measured 0 (fee b) (restrict S b) Y q _).mpr (p t)

theorem forest (u : Paper.unitLength (pull S b).diagram = normalization S)
    (B : ForestRR S D) : Paper.ForestRR (pull S b).diagram D := by
  intro m X g
  rw [reference,u,← actual_matching b hb h X]
  apply B
  rwa [actual_graph b hb]

theorem deletion (u : Paper.unitLength (pull S b).diagram = normalization S)
    (d : DeletionRR S D) : Paper.DeletionRR (pull S b).diagram D := by
  intro m X i P hp g
  have eq : put b (Paper.plus X i P) = Paper.plus (put b X) i P :=
    Rebase.put_plus _ _ X i P
  rw [reference,reference,eq,u,← actual_matching b hb h]
  apply d _ _ _ _ hp
  rwa [actual_graph b hb]


end AllPairs
end RimEuler
