import Ring.Parity
import Ring.Window

/-! Frame and spectral hypotheses used for the consequences in §§7–8.
We allow a different frame for four axes. Only restriction to the actual
exterior profiles is needed for the guard hypotheses. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}

def costs (D : Spectrum G Ω) (x : Edge n → Signed G) (i : Edge n) :=
  quadratic D (x i)

theorem energy_nn (D : Spectrum G Ω) (a : Signed G) : 0 ≤ quadratic D a :=
  div_nonneg (tsum_nonneg (fun _ => sq_nonneg _)) (by norm_num)

theorem costs_nn (D : Spectrum G Ω) (x : Edge n → Signed G) (i : Edge n) : 0 ≤ costs D x i :=
  energy_nn D _

def bare (x : Edge n → Signed G) : Label n → Signed G :=
  Sum.elim (Sum.elim x 0) 0

variable [MeasurableSpace G]
/-- All supplied seam masses are debited before choosing the unary pins. -/
def exhibit (L : Level G) (x : Edge n → Signed G) (w : Edge n → ℝ) : Divisor n L :=
  ⟨fun i => (w i - Cells.fees (bare x) i) • arch L, bare x⟩

theorem exhibit_width (h : ∑ v, L.archWeight v = 1) (x : Edge n → Signed G)
    (w : Edge n → ℝ) : widthsOf (exhibit L x w) = w := by
  ext i
  simp only [widthsOf,exhibit,mass_smul,arch_mass h,mul_one,sub_add_cancel]

theorem exhibit_rim (x : Edge n → Signed G) (w : Edge n → ℝ) :
    rim (exhibit L x w) = x := rfl

theorem exhibit_other (x : Edge n → Signed G) (w : Edge n → ℝ) :
    other (exhibit L x w) = 0 := rfl

theorem exhibit_circle (D : Spectrum G Ω) (x : Edge n → Signed G) (w : Edge n → ℝ) :
    circle (exhibit L x w) D := by
  rintro ((i|j)|e) t
  · exact (t i rfl).elim
  · exact map_zero _
  · exact map_zero _

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

open Quantitative
variable {W : Diagram n (level K)}

structure FrameInput (W : Diagram n (level K)) (F : Models.Continuation U)
    (b : Outside n (Gal K)) where
  formula : separatedFormula F
  count : ZeroCount F
  interpolation : Book2283 F.spectrum
  inertia : SubsetInertia W F.spectrum
  forest : ForestLaw W F.spectrum
  deletion : EffectiveLaw W F.spectrum
  guards : Original (restrict (base W) b).diagram (functions_spec (Gal K))

namespace FrameInput
variable {b : Outside n (Gal K)}

def ofSlot (e : separatedFormula F) (Z : ZeroCount F) (I : Corollary65 F)
    (w : SubsetInertia W F.spectrum) (f : ForestLaw W F.spectrum)
    (s : SlotLaw W F.spectrum)
    (o : Original (restrict (base W) b).diagram (functions_spec (Gal K))) :
    FrameInput W F b :=
  ⟨e,Z,direct F I,w,f,from_slot (arch_total (K:=K)) f s,o⟩

theorem value {X : Divisor n (level K)} (a : FrameInput W F (other X))
    (u : circle X F.spectrum) :
    chi W X = lambda W *
      (rimPoly (widthsOf X) (costs F.spectrum (rim X)) - traceSum F.spectrum (rim X)) := by
  have y := (sums W X).unique (printed a.formula a.count (subset_wide a.inertia)
    a.forest a.deletion X u a.guards a.interpolation)
  rw [poly_identity (arch_total (K:=K)) X u] at y
  exact y

theorem given (a : FrameInput W F 0) (x : Edge n → Signed (Gal K)) (w : Edge n → ℝ) :
    chi W (exhibit (level K) x w) = lambda W *
      (rimPoly w (costs F.spectrum x) - traceSum F.spectrum x) := by
  have h := value (X:=exhibit (level K) x w) a (exhibit_circle _ _ _)
  rwa [exhibit_width (arch_total (K:=K)),exhibit_rim] at h

end FrameInput
end RingPaper
