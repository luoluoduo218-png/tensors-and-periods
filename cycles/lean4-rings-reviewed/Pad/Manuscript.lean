import Pad.SectionThree
import Pad.Direct

/-! The §3 estimate at the number field level in the same normalization
as the main result. The cycle module is deliberately not imported. -/
set_option autoImplicit false
noncomputable section
open NumberField SlotBridge Quantitative
namespace ATG.Cycle.Fine.Fields
open Analytic
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ} {s a M : ℝ}
  {R : Complexes n (seam (Gal K)) (level K)}

theorem one_small_edge (H : Book2283 F.spectrum) (Z : ZeroCount F)
    (ha : 0 < a) (ha' : a < 1/2) (e : EulerData R F.spectrum s)
    (h : Inertia R F.spectrum) (hM : 0 ≤ M) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℝ) (X : Twist n (Signed (Gal K)) ((level K).At m)), X.chord = 0 →
    ∀ f : Edge n → Quantitative.Test (Gal K), (∀ i, Decay a (f i)) →
    (∀ i, Quantitative.packet F.spectrum (f i) = F.spectrum.fourier (X.rim i)) →
    (∀ i, paperSize a j (f i) ≤ M) →
    ∀ i ε, 0 ≤ ε → ε ≤ 1 → paperSize a j (f i) ≤ ε →
      |R.euler ((level K).atBand m X) -
        s * matching F.spectrum (fullWidth (level K) m X) X.rim| ≤ C * ε :=
  small_edge ((book_iff _).mp H) Z.count ha ha' e h (arch_total (K:=K)) hM

end ATG.Cycle.Fine.Fields
