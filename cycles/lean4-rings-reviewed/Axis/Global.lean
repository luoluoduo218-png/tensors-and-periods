import Axis.Coordinates

/-! One width on the full set of places. Extension by zero makes
the weighted sum finite independently of the band of definition. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


def placeWeight (L : Level G) : L.All → ℝ :=
  Sum.elim L.archWeight fun v => L.primeWeight v.1 v.2

theorem weights_at (m : ℝ) (v : L.At m) :
    placeWeight L (L.place m v) = (L.places m).β v := by cases v <;> rfl

def globalWidth (X : L.Divisor n (Signed G)) (b : Outside n G) (i : Edge n) :=
  ((∑' v : L.All, placeWeight L v * X.val.unary i v) + incident X.val.rim X.val.chord i) + fee b i

theorem extend_mass (X : Div n L M) (i : Edge n) :
    HasSum (fun v : L.All => placeWeight L v * (L.atBand M X).val.unary i v)
      (unaryMass (L.places M).β X i) := by
  classical
  have a : HasSum (fun v : L.All => placeWeight L v * (L.atBand M X).val.unary i v)
      (∑ v ∈ univ.image (L.place M), placeWeight L v * (L.atBand M X).val.unary i v) := by
    apply hasSum_sum_of_ne_finset_zero
    intro v h
    have u : ¬∃ i, L.place M i = v := fun ⟨j,e⟩ => h (mem_image.mpr ⟨j,mem_univ _,e⟩)
    simp [Level.atBand,Level.expand,Function.extend,u]
  rw [sum_image (L.distinct M).injOn] at a
  simpa only [Level.atBand,Level.expand,(L.distinct M).extend_apply,weights_at,unaryMass] using a

theorem global_at [MeasurableSpace G] [MeasurableSingletonClass G] (X : Div n L M)
    (b : Outside n G) : globalWidth (L.atBand M X) b = adjusted X b := by
  rw [widths_eq]
  funext i
  rw [globalWidth,(extend_mass X i).tsum_eq]
  rfl

theorem agrees_across [MeasurableSpace G] [MeasurableSingletonClass G] {N : ℝ}
    {X : Div n L M} {Y : Div n L N} (b : Outside n G)
    (e : L.atBand M X = L.atBand N Y) :
    X.rim = Y.rim ∧ X.chord = Y.chord ∧ adjusted X b = adjusted Y b := by
  refine ⟨congrArg (fun Z => Z.val.rim) e,congrArg (fun Z => Z.val.chord) e,?_⟩
  rw [← global_at,← global_at,e]

end AllPairs
end RimEuler
