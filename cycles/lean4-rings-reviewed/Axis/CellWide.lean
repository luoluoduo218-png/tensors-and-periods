import Axis.CellThird
import Axis.CellStar

/-! Restriction of full-width inertia to the place-cells diagram. The
allowances, masses and widths are computed over all pairs. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (W : Diagram n L) (D : Spectrum G Ω)

def WideLaw : Prop :=
  ∀ (X : Divisor n L) (s : Label n → Signed G),
    (∀ e, Allowance D (X.profile e) (s e)) →
    (∀ i, fees s i ≤ widthsOf X i) →
    ∀ j : ℤ, 0 < j → IsZero ((Hfun W.Big j).obj (W.R X))

theorem fees_table (x : Div n L M) (b : Outside n G) (i : Edge n) :
    fees (parts x b) i = incident x.rim x.chord i + fee b i := by
  have z := congrFun (widths_eq b x) i
  change unaryMass (L.places M).β x i + fees (parts x b) i =
    unaryMass (L.places M).β x i + incident x.rim x.chord i + fee b i at z
  exact add_left_cancel (z.trans (add_assoc _ _ _))

variable {W D}

theorem base_wide (w : WideLaw W D) : WideRule (base W) D := by
  intro m X b u v t a c d paid j e
  let Y : Div n L m := ⟨0,u,v⟩
  refine w (embedTable X b) (parts Y t) ?_ ?_ j e
  · rintro ((k|r)|s)
    · exact a k
    · exact c r
    · exact d s
  · intro i
    rw [widths_table,widths_eq,fees_table]
    exact paid i

variable (h : ∑ v, L.archWeight v = 1) (f : ForestLaw W D)
    (a : SlotLaw W D) (X : Divisor n L) (u : circle X D)
include h f a u

theorem third_by_cone : Quantitative.EulerData
    (core (base W) (other X) (fan X)).diagram D (lambda W) :=
  third h f (from_slot h f a) X u

theorem cone_four (i : Edge n) (P : Pole L) :
    HasSum (fun j => termAt W (increase X i P) j - termAt W X j)
      (lambda W * mass P * poly X D (univ.erase i)) :=
  equation_four (from_slot h f a) X u i P

end RimEuler.Cells
