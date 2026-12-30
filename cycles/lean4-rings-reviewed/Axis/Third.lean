import Axis.Signed

/-! The three old EulerData fields are now conclusions. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

open Quantitative
variable {R : Complexes n (seam G) L} {D : Spectrum G Ω}
    (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)

include H h inert

/-- A more general width change, for arbitrary (possibly nonzero)
fixed null chords on the same band. -/
theorem equal_width {X Y : Div n L M} (c : Clean D X) (rim : X.rim = Y.rim)
    (ch : X.chord = Y.chord) (w : width X = width Y) :
    atDiv R X = atDiv R Y := by
  have q := all_axes H h inert c rim ch
  unfold residual value at q
  rw [w,rim] at q
  exact sub_left_inj.mp q

theorem width_form (X : Div n L M) (c : Clean D X) :
    atDiv R X = atDiv R (realize L 0 (width X) X.rim X.chord) := by
  have q := equal_width H h inert (Y:=realize L M (width X) X.rim X.chord)
    c rfl rfl (realizes h _ _ _).symm
  unfold atDiv at q ⊢
  rw [band_eq] at q
  exact q

theorem rewrite_width (X : Div n L M) (hc : X.chord = 0) :
    R.euler (L.atBand M X) = χ R (fullWidth L M X) X.rim := by
  have q := width_form H h inert X (clean_zero D hc)
  rw [hc,to_normal,width_full hc] at q
  exact q

theorem normal_residual (w v : Edge n → ℝ) (x : Edge n → Signed G) :
    χ R w x - scale R * intrinsic D w x = χ R v x - scale R * intrinsic D v x := by
  have z := all_axes H h inert (X:=realize L 0 w x 0) (Y:=realize L 0 v x 0)
    (clean_zero D rfl) rfl rfl
  unfold residual at z
  rw [value_all,value_all,to_normal,to_normal,realizes h,realizes h] at z
  exact z

theorem unary (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n) (t : ℝ) :
    χ R (Function.update w i t) x - χ R w x =
      scale R * intrinsic D (Function.update w i t) x - scale R * intrinsic D w x := by
  linarith [normal_residual H h inert (Function.update w i t) w x]

theorem third_gap : EulerData R D (scale R) where
  widths _ X := rewrite_width H h inert X
  unary := unary H h inert
  forest := normal_forest H h inert

end RimEuler
