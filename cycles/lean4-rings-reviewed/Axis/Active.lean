import Axis.Widths
import Axis.Match

/-! Volume I L9207–9223, 9259–9277, 9334–9339 and 9375–9414.
The only diagrams needed here have U = V = ∅ and zero or one imposed
unary cut. No formula for the normalization of either diagram is an
input. The price of an uncut unit rectangle will be recovered from H⁰. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

abbrev Stage (n : ℕ) (L : Level G) (M : ℝ) := Option (Pin n L M)

def active : Stage n L M → Finset (Edge n)
  | none => univ
  | some p => univ.erase p.axis

def fixed : Stage n L M → Div n L M → Div n L M → Prop
  | none, _, _ => True
  | some p, X, Y => X.unary p.axis = Y.unary p.axis ∧ X.chord = Y.chord ∧
      ∀ e, p.axis ∈ ends e → X.rim e = Y.rim e

theorem fixed_self (q : Stage n L M) (X : Div n L M) : fixed q X X := by
  cases q <;> simp [fixed]

variable (R : Complexes n (seam G) L) (D : Spectrum G Ω)

def complex (X : Div n L M) : Stage n L M → CochainComplex R.Big ℤ
  | none => R.R (L.atBand M X)
  | some p => p.slot X R

def value (X : Div n L M) (A : Finset (Edge n)) :=
  polynomial (width X) (energy D X.rim) A (support D X.rim)

/-- A single graph theorem on actual complexes. The number b is
chosen before the active poles and active seams. The existence of
finite representatives is the part of L8118–8122 needed here. -/
def ActiveRR : Prop :=
  ∀ {m : ℝ} (q : Stage n L m) (X : Div n L m), Clean D X →
    ∃ b : ℝ, ∀ Y : Div n L m, fixed q X Y → Clean D Y →
      RimEuler.Forest (induced (active q) (support D Y.rim)) →
      ∃ c : FiniteH R.embed (complex R Y q),
        euler R.len (n+4) c = b * value D Y (active q)

/-- Everything on the left is computed in the original diagram. -/
def atDiv (X : Div n L M) := R.euler (L.atBand M X)

def rectangle (n : ℕ) (L : Level G) (M : ℝ) : Div n L M :=
  realize L M (fun _ => 1) 0 0

def scale := R.len.val (R.H (L.atBand 0 (rectangle n L 0)) 0)

theorem scale_nn : 0 ≤ scale R := R.len.nn _

theorem value_all (X : Div n L M) :
    value D X univ = Quantitative.intrinsic D (width X) X.rim :=
  written D X.rim _

theorem none_value {X : Div n L M} (c : FiniteH R.embed (complex R X none)) :
    euler R.len (n+4) c = atDiv R X :=
  unique R.len (n+4) c (reps R (L.atBand M X))

theorem some_value {X : Div n L M} {p : Pin n L M}
    (c : FiniteH R.embed (complex R X (some p))) :
    euler R.len (n+4) c = atDiv R X - atDiv R (p.lower X) :=
  pin_difference R p X c


end RimEuler
