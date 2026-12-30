import Ring.Main
/-! Independent comparison of public inputs to Vol. I.
No upstream result is declared as a global axiom. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits NumberField SlotBridge Quantitative Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper.Review
attribute [local instance] discrete atoms
variable {n : ℕ} {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : U.Continuation}
  {W : Diagram n (level K)}

def finiteChi (W : Diagram n (level K)) (Y : Divisor n (level K)) :=
  ∑ j ∈ range (n+4), (-1:ℝ)^j * W.len.val ((finiteH W Y (j:ℤ)).small)

theorem value (Y : Divisor n (level K)) : finiteChi W Y = chi W Y := rfl

/-- L9188–9223, without any infinite series as an input. -/
def forestText (W : Diagram n (level K)) (F : U.Continuation) :=
  ∀ Y : Divisor n (level K), (Graph.asGraph (graph Y F.spectrum)).IsAcyclic →
    finiteChi W Y = lambda W * poly Y F.spectrum univ

theorem forest_iff : ForestLaw W F.spectrum ↔ forestText W F := by
  constructor
  · intro h Y g
    exact (sums W Y).unique (h Y g)
  · intro h Y g
    rw [← h Y g]
    exact sums W Y

/-- L9461–9477 with S={i}. No sign assumption on the other entries. -/
def deletionText (W : Diagram n (level K)) (F : U.Continuation) :=
  ∀ (Y : Divisor n (level K)) (i : Edge n) (P : Pole (level K)),
    Cells.Effective P →
    ((Graph.asGraph (graph Y F.spectrum)).induce
       (↑(univ.erase i) : Set (Edge n))).IsAcyclic →
    finiteChi W (increase Y i P) - finiteChi W Y =
      lambda W * mass P * poly Y F.spectrum (univ.erase i)

theorem deletion_iff : EffectiveLaw W F.spectrum ↔ deletionText W F := by
  constructor
  · intro h Y i P p g
    exact ((sums W _).sub (sums W _)).unique (h Y i P p g)
  · intro h Y i P p g
    rw [← h Y i P p g]
    exact (sums W _).sub (sums W _)

/-- Finite cohomology of the actual cones is the only additional
object-existence fact needed in the reverse direction (L8118–8122). -/
def finiteSlot (W : Diagram n (level K)) :=
  ∀ (Y : Divisor n (level K)) i P (p : Cells.Effective P),
    Nonempty (FiniteH W.embed (slot W Y i P p))

theorem slot_iff (f : ForestLaw W F.spectrum) (c : finiteSlot W) :
    SlotLaw W F.spectrum ↔ deletionText W F := by
  refine ⟨fun a => deletion_iff.mp (from_slot (arch_total (K:=K)) f a), ?_⟩
  intro h Y i P p
  refine ⟨lambda W * mass P, ?_⟩
  intro Z _ g
  obtain ⟨u⟩ := c Z i P p
  refine ⟨u,?_⟩
  rw [← h Z i P p g]
  exact slot_sum W Z i P p u

theorem unit_iff : UnitObject W ↔ lambda W = 1 := by
  refine ⟨normalized W, fun h => ?_⟩
  let Q := finiteH W (reference n (level K)) 0
  exact ⟨Q.small,h,⟨Q.iso⟩⟩

/-- L1853–1860, constants absorbed at a fixed field. -/
def countText (F : U.Continuation) :=
  ∃ a b : ℝ, ∀ v : ℝ, ∀ s : Finset F.Occurrence, (∀ z ∈ s, |z.2.1-v| ≤ 1) →
    ∑ z ∈ s, (U.dim z.1 : ℝ) ≤ a + b * Real.log (2+|v|)

theorem count_iff : Nonempty (ZeroCount F) ↔ countText F := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.C,h.C,fun v s p => ?_⟩
    simpa only [mul_add,mul_one] using h.window v s p
  · rintro ⟨a,b,h⟩
    refine ⟨⟨|a|+|b|,by positivity,?_⟩⟩
    intro v s p
    have l : 0 ≤ Real.log (2+|v|) := Real.log_nonneg (by linarith [abs_nonneg v])
    apply (h v s p).trans
    rw [mul_add,mul_one]
    exact add_le_add ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))
      (mul_le_mul_of_nonneg_right ((le_abs_self b).trans
        (le_add_of_nonneg_left (abs_nonneg a))) l)

theorem audited (z : countText F) (e : separatedFormula F)
    (a : Corollary65 F) (w : WideLaw W F.spectrum)
    (f : forestText W F) (d : deletionText W F)
    (X : Divisor n (level K)) (u : circle X F.spectrum)
    (o : Original (restrict (base W) (other X)).diagram (functions_spec (Gal K))) :
    Manuscript W X F (lambda W) := by
  obtain ⟨Z⟩ := count_iff.mpr z
  exact equation_two Z e w (forest_iff.mpr f) X u o (direct F a)
    (deletion_iff.mpr d)

end RingPaper.Review

