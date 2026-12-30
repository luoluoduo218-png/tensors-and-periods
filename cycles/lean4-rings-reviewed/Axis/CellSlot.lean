import Axis.CellShift

/-! A single effective cut, including a time anchor. The only
comparison is the map of the actual divisor diagram at its two corners. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (W : Diagram n L) (X : Divisor n L) (i : Edge n) (P : Pole L) (e : Effective P)

def slot := mappingCone (W.up (positive X i P e))

theorem slot_support (j : ℤ) (b : j < 0 ∨ (n:ℤ)+3 < j) :
    IsZero ((H W.Big j).obj (slot W X i P e)) := by
  by_cases t : j = -1
  · subst j
    exact W.single _ (one X i P)
  exact cone_positive (W.up (positive X i P e)) j (W.amplitude X _ (by omega)) (W.amplitude _ j b)

theorem slot_sum (c : FiniteH W.embed (slot W X i P e)) :
    HasSum (signedLength W.len c) (chi W (increase X i P) - chi W X) := by
  have z := W.single (positive X i P e) (one X i P)
  have price : euler W.len (n+4) c = chi W (increase X i P) - chi W X :=
    cone_difference W.len (n+4) (W.up (positive X i P e))
      (finiteH W _) (finiteH W _) c (mono_of_cone _ 0 z) (W.amplitude X _ (by omega))
  rw [← price]
  exact complete_sum _ _ _ fun j h => slot_support W X i P e j (by omega)

/-- Frozen data, not just equality of their widths or packets. -/
def unchanged (Y : Divisor n L) : Prop :=
  X.pole i = Y.pole i ∧ ∀ a, i ∈ key a → X.profile a = Y.profile a

variable [MeasurableSpace G] (D : Spectrum G Ω)

def Erasable : Prop :=
  ((Graph.asGraph (graph X D)).induce (↑(univ.erase i) : Set (Edge n))).IsAcyclic

/-- L9207–9223 on actual twists. -/
def ForestLaw : Prop :=
  ∀ Y : Divisor n L, (Graph.asGraph (graph Y D)).IsAcyclic →
    HasSum (termAt W Y) (lambda W * poly Y D univ)

/-- L9461–9477, one nonnegative increment. -/
def EffectiveLaw : Prop :=
  ∀ (Y : Divisor n L) j Q, Effective Q → Erasable Y j D →
    HasSum (fun t => termAt W (increase Y j Q) t - termAt W Y t)
      (lambda W * mass Q * poly Y D (univ.erase j))

/-- The active-forest result on the slot Y → Y+Q with q=0, k=1.
The price is chosen before changing the remaining active axes. -/
def SlotLaw : Prop :=
  ∀ (Y : Divisor n L) j Q (p : Effective Q), ∃ r : ℝ,
    ∀ Z : Divisor n L, unchanged Y j Z → Erasable Z j D →
    ∃ c : FiniteH W.embed (slot W Z j Q p),
      HasSum (signedLength W.len c) (r * poly Z D (univ.erase j))

variable {W D}

theorem forest_value (f : ForestLaw W D) (h : Graph.forest (graph X D)) :
    chi W X = lambda W * poly X D univ :=
  (sums W X).unique (f X (Graph.leaf_acyclic h))

theorem effective_value (d : EffectiveLaw W D) (hp : Effective P) (g : Erasable X i D) :
    chi W (increase X i P) - chi W X = lambda W * mass P * poly X D (univ.erase i) :=
  ((sums W _).sub (sums W _)).unique (d X i P hp g)

end RimEuler.Cells
