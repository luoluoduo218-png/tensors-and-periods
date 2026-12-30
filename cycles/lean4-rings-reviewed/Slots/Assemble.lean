import Slots.Width
import ATG.Real

/-!
Discharge the old CohomologyLaws parameter constructively.
The three remaining identities from the old Deletion parameter
are kept in a separate input. Inertia is supplied only once.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic

namespace SlotBridge
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G} {R : Complexes n (seam G) L} {B : Control D} {s : ℝ}

structure Volume (R : Complexes n (seam G) L) (D : Spectrum G Ω) : Prop where
  wide : Inertia R D
  slots : SlotBridge.Frame R

/-- Independent of slot comparison. These are the other hypotheses
on Euler values, not supplied by the four map arguments. -/
structure EulerInputs (R : Complexes n (seam G) L) (B : Control D) (s : ℝ) : Prop where
  widths : ∀ M (X : Twist n (Signed G) (L.At M)), X.chord = 0 →
    R.euler (L.atBand M X) = χ R (fullWidth L M X) X.rim
  unary : ∀ (w : Edge n → ℝ) (x : Edge n → Signed G) i t,
    χ R (Function.update w i t) x - χ R w x =
      s * matchingValue n B.family (Function.update w i t) (packet B.P x) -
      s * matchingValue n B.family w (packet B.P x)
  forest : ∀ (w : Edge n → ℝ) (x : Edge n → Signed G) i, D.fourier (x i) = 0 →
    χ R w x = s * matchingValue n B.family w (packet B.P x)

def EulerInputs.deletion (e : EulerInputs R B s) (w : Inertia R D) : Deletion R B s where
  inertia M X hc y h h' j p _ := w M X (rim_wide X hc y h h') j (by omega)
  widths := e.widths
  unary := e.unary
  forest := e.forest

namespace Volume

/-- All the geometric uses in the original code are proved in this
construction. Neither the threshold nor any quotient law is an input. -/
def laws (v : Volume R D) (E : Deletion R B s) (T : Padding B)
    (h : ∑ i, L.archWeight i = 1) : CohomologyLaws E T h where
  reserve _ := SlotBridge.reserve T
  maps c M hc wc Y b hw := by
    let F := functions_spec G
    let u := L.unit M
    have w := upper_of_reserve T v.wide (board Y u b F)
      (fun U i => (le_max_left _ _).trans (hw U i))
    exact {
      path := v.slots.path F c M hc wc Y u b w
      pin := v.slots.pin F c M hc wc Y u b w
      join := v.slots.join F c M hc wc Y u b w
      closePair := v.slots.closePair F c M hc wc Y u b w
    }

/-- The same additive widening gives both the old numerical bounds
and the cohomological hypothesis on every corner, even off the rim. -/
theorem common_widening (v : Volume R D) (E : Deletion R B s) (T : Padding B)
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ)
    (hc : (seam G).cut c) (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (b : Edge n → ℝ) :
    ∃ r : ℝ, ∀ t, r ≤ t →
      Y.isWide (L.unit M) (lifted b t) (E.geometry T h M (reserve T)) ∧
      ((board Y (L.unit M) (lifted b t) (functions_spec G)).chain R).Upper ∧
      Y.Rules (L.unit M) (lifted b t) (E.geometry T h M (reserve T)) (functions_spec G) := by
  obtain ⟨r,hr⟩ := Y.eventuallyWide (L.unit M) b (E.geometry T h M (reserve T)) (L.normalized h M)
  refine ⟨r, fun t ht => ⟨hr t ht, ?_, (v.laws E T h).maps c M hc wc Y _ (hr t ht)⟩⟩
  exact upper_of_reserve T v.wide _ (fun U i => (le_max_left _ _).trans (hr t ht U i))

end Volume
end SlotBridge
