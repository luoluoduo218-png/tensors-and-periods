import Slots.Assemble

/-! The Euler input is expressed before choosing the jet order.
The numeric matching value only uses the raw Fourier entries.
No equality between quotient norms at different orders is asserted. -/
set_option autoImplicit false
noncomputable section
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
    {L : Level G} {n : ℕ} {R : Complexes n (seam G) L} {s : ℝ}

def intrinsic (D : Spectrum G Ω) (w : Edge n → ℝ) (x : Edge n → Signed G) :=
  ATG.Cycle.model (prev n) w 0 0 (fun i _ => quadratic D (x i)) (fun _ => false)

theorem raw_identity (B : Control D) (w : Edge n → ℝ) (x : Edge n → Signed G) :
    matchingValue n B.family w (ATG.Cycle.packet B.P x) = intrinsic D w x := rfl

structure EulerData (R : Complexes n (seam G) L) (D : Spectrum G Ω) (s : ℝ) : Prop where
  widths : ∀ M (X : Twist n (Signed G) (L.At M)), X.chord = 0 →
    R.euler (L.atBand M X) = χ R (fullWidth L M X) X.rim
  unary : ∀ (w : Edge n → ℝ) (x : Edge n → Signed G) i t,
    χ R (Function.update w i t) x - χ R w x =
      s * intrinsic D (Function.update w i t) x - s * intrinsic D w x
  forest : ∀ (w : Edge n → ℝ) (x : Edge n → Signed G) i, D.fourier (x i) = 0 →
    χ R w x = s * intrinsic D w x

theorem order_free (B : Control D) : EulerInputs R B s ↔ EulerData R D s := by
  constructor
  · intro e
    exact ⟨e.widths,e.unary,e.forest⟩
  · intro e
    exact ⟨e.widths,e.unary,e.forest⟩

theorem reindex (B B' : Control D) : EulerInputs R B s ↔ EulerInputs R B' s :=
  (order_free B).trans (order_free B').symm

end Quantitative
