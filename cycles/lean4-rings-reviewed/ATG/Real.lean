import ATG.Euler
import ATG.Row
import ATG.Gaussian

/-! End-to-end specialization, keeping the outstanding first-volume
statements explicit in the theorem type. No two-seam identity, abstract
packet map, Haar pushforward, derivative tail, cost, or division input. -/
set_option autoImplicit false
noncomputable section
open Finset Real Filter Topology NumberField
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
  {B : Control D} {L : Level G} {R : Complexes n (seam G) L} {s : ℝ}

/-- The two monicity statements from the forest bound, and the two
zero-map statements from Rules 3 and 4. The reserve allows room for
all the auxiliary chords. -/
structure CohomologyLaws (E : Deletion R B s) (T : Padding B) (h : ∑ v, L.archWeight v = 1) where
  reserve : ℝ → (Edge n → Signed G) → (Fin n → Signed G) → Edge n → ℝ
  maps : ∀ c M hc hw, ∀ Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc hw),
    ∀ b, Y.isWide (L.unit M) b (E.geometry T h M (reserve M)) →
      Y.Rules (L.unit M) b (E.geometry T h M (reserve M)) (functions_spec G)

variable [MeasurableSpace G] [MeasurableSingletonClass G]

def quadratic (D : Spectrum G Ω) (a : Signed G) : ℝ :=
  (∑' z, Spectral.hs (D.fourier a z)^2) / 2

def WeilLimit (L : Level G) (D : Spectrum G Ω) (b : ℕ → G → G → ℝ) :=
  ∀ M a, Cut a → window (seam G) a (-M) M →
    Tendsto (fun m => (L.places M).selfTerm (seam G) (b m) m a) atTop
      (𝓝 ((seam G).μ a * (seam G).ν a - quadratic D a))

def toProfile (B : Control D) {b : ℕ → G → G → ℝ} (W : WeilLimit L D b) :
    Profile (seam G) B.P B.family L where
  add := Cut.add
  b := b
  integrable M _ ha hw m := (L.places M).integrable (functions_spec G) ha hw (b m) m
  single := W

theorem polarized_formula (B : Control D) {b : ℕ → G → G → ℝ} (W : WeilLimit L D b)
    (c : Signed G) (M : ℝ) (hc : Cut c) (hw : window (seam G) c (-M) (-1)) :
    TwoSeams B.P B.family ((L.places M).atlas (seam G) (functions_spec G) c M hc hw) :=
  (toProfile B W).polarize (functions_spec G) (mass_spec G) c M hc hw

def assemble (T : Padding B) (E : Deletion R B s) (h : ∑ v, L.archWeight v = 1)
    (rules : CohomologyLaws E T h) {b : ℕ → G → G → ℝ} (W : WeilLimit L D b) :
    Inputs (seam G) (E.arithmetic T h) B.family 0 where
  functions := functions_spec G
  haar := haar G
  packetIntegral := B.packets
  mass := mass_spec G
  level := L
  explicit := polarized_formula B W
  frames c M hc hw := (E.geometry T h M (rules.reserve M)).frames
    (T:= (L.places M).atlas (seam G) (functions_spec G) c M hc hw)
    (functions_spec G) (L.unit M) (L.normalized h M) (rules.maps c M hc hw) 0

def traceSum (D : Spectrum G Ω) (x : Edge n → Signed G) : ℝ :=
  ∑' z, (List.ofFn (fun i : Edge n =>
    if i = 0 then Matrix.conjTranspose (D.fourier (x i.rev) z)
    else D.fourier (x i.rev) z)).prod.trace.re

theorem cycle (T : Padding B) (E : Deletion R B s) (hs : 0 ≤ s) (h : ∑ v, L.archWeight v = 1)
    (rules : CohomologyLaws E T h) {b : ℕ → G → G → ℝ} (W : WeilLimit L D b)
    (w : Edge n → ℝ) (x : Edge n → Signed G) :
    χ R w x = s * (matchingValue n B.family w (packet B.P x) - traceSum D x) := by
  apply Fine.formula (seam G) (E.arithmetic T h) B.family s (assemble T E h rules W)
    hs (fun _ _ => rfl) Supported _ B.truncate
  intro i a
  obtain ⟨y,u,e,_⟩ := T.supported i a
  exact ⟨y,u,e⟩

end ATG.Cycle.Fine.Analytic

namespace ATG.Cycle.Fine.Fields
open Analytic

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {n : ℕ} {Ω : Type}

local instance discrete : MeasurableSpace (Gal K) := ⊤
local instance atoms : MeasurableSingletonClass (Gal K) := ⟨fun _ => trivial⟩

theorem ring_formula {D : Spectrum (Gal K) Ω} (B : Control D) (T : Padding B)
    (R : Complexes n (seam (Gal K)) (level K))
    {s : ℝ} (hs : 0 ≤ s) (E : Deletion R B s)
    (rules : CohomologyLaws E T (arch_total (K:=K))) {b : ℕ → Gal K → Gal K → ℝ}
    (W : WeilLimit (level K) D b)
    (w : Edge n → ℝ) (x : Edge n → Signed (Gal K)) :
    R.euler ((level K).atBand 0 (normalForm (level K) w x)) =
      s * (matchingValue n B.family w (packet B.P x) - traceSum D x) :=
  cycle T E hs arch_total rules W w x

end ATG.Cycle.Fine.Fields
