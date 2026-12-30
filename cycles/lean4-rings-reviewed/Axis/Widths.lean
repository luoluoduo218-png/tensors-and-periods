import Axis.Slot
import Axis.Incidence
import Slots.Width

/-! Full widths count every incident mass. Neither a zero packet
nor a deleted vertex is a reason to remove a mass. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

def width (X : Div n L M) := widthAt L M X

def Clean (D : Spectrum G Ω) (X : Div n L M) :=
  ∀ j, D.fourier (X.chord j) = 0

theorem clean_zero {X : Div n L M} (D : Spectrum G Ω) (h : X.chord = 0) :
    Clean D X := by
  intro j
  rw [h,Pi.zero_apply,map_zero]

theorem width_full {X : Div n L M} (h : X.chord = 0) :
    width X = fullWidth L M X := funext (rim_width X h)

theorem all_incident (X : Div n L M) (i : Edge n) :
    width X i = (∑ v, (L.places M).β v * X.unary i v) +
      ((∑ e, ((if e = i then src (seam G) e (X.rim e) else 0) +
           (if after n e = i then dst (seam G) e (X.rim e) else 0))) +
        chordCharge X.chord i) := by
  have eq (e) : after n e = i ↔ e = prev n i := (after n).eq_symm_apply.symm
  simp only [sum_add_distrib,eq,sum_ite_eq',mem_univ,if_true]
  rfl

namespace Pin
variable (P : Pin n L M) (X : Div n L M)

@[simp] theorem same_rim : (P.lower X).rim = X.rim := by
  funext i
  simp [lower,piece,Piece.lower,Piece.seam]

@[simp] theorem same_chord : (P.lower X).chord = X.chord := by
  funext i
  simp [lower,piece,Piece.lower,Piece.seam]

theorem width_lower (j : Edge n) :
    width (P.lower X) j = width X j - if j = P.axis then P.mass else 0 := by
  unfold width widthAt unaryMass
  rw [same_rim,same_chord]
  by_cases e : j = P.axis
  · simp only [lower,piece,Piece.lower,Piece.pole,e,if_true,mul_sub,sum_sub_distrib,mass]
    ring
  · simp [lower,piece,Piece.lower,Piece.pole,e]

theorem apart (j : Edge n) (h : j ≠ P.axis) :
    width (P.lower X) j = width X j := by simp [width_lower,h]

theorem mass_diff : width X P.axis - width (P.lower X) P.axis = P.mass := by
  rw [width_lower,if_pos rfl]
  ring

end Pin

/-- Uniform archimedean unary parts realize any given adjusted
widths on the same band. All seams, even null ones, are retained. -/
def realize (L : Level G) (M : ℝ) (w : Edge n → ℝ)
    (x : Edge n → Signed G) (y : Fin n → Signed G) : Div n L M where
  unary i v := (w i - incident x y i) * L.unit M v
  rim := x
  chord := y

theorem realizes (h : ∑ v, L.archWeight v = 1) (w : Edge n → ℝ)
    (x : Edge n → Signed G) (y : Fin n → Signed G) :
    width (realize L M w x y) = w := by
  funext i
  have q : unaryMass (L.places M).β (realize L M w x y) i = w i - incident x y i := by
    unfold unaryMass
    calc
      _ = (w i - incident x y i) * ∑ v, (L.places M).β v * L.unit M v := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        simp only [realize]
        ring
      _ = _ := by rw [L.normalized h,mul_one]
  unfold width widthAt
  rw [q]
  exact sub_add_cancel _ _


end RimEuler
