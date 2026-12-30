import Conv.Path
import Conv.Integral

/-! The energy polarization B of the manuscript equals twice the
bilinear form called Q(f,h) at Vol. I lines 1909–1913. -/
set_option autoImplicit false
noncomputable section
open Finset RimEuler
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic

namespace RingPaper
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} (D : Spectrum G Ω)

def polar (a b : Signed G) := quadratic D (a+b) - quadratic D a - quadratic D b

theorem polar_summand (a b : Signed G) (z : Ω) :
    (Matrix.conjTranspose (D.fourier b z) * D.fourier a z).trace.re =
      (ATG.Spectral.hs (D.fourier (a+b) z)^2 - ATG.Spectral.hs (D.fourier a z)^2 -
        ATG.Spectral.hs (D.fourier b z)^2)/2 := by
  rw [map_add,Pi.add_apply]
  exact polarTerm _ _

theorem polar_eq (a b : Signed G) :
    polar D a b = polar D b a := by
  unfold polar
  rw [add_comm a b]
  ring

variable (e : ∀ a, Summable (fun z => ATG.Spectral.hs (D.fourier a z)^2))
include e

theorem polar_hasSum (a b : Signed G) :
    HasSum (fun z => (Matrix.conjTranspose (D.fourier b z) * D.fourier a z).trace.re)
      (polar D a b) := by
  simp_rw [polar_summand]
  have h := (((e (a+b)).sub (e a)).sub (e b)).div_const 2
  convert h.hasSum using 1
  rw [tsum_div_const, ((e (a+b)).sub (e a)).tsum_sub (e b), (e (a+b)).tsum_sub (e a)]
  unfold polar quadratic
  ring

theorem polar_sum (a b : Signed G) :
    polar D a b = ∑' z, (Matrix.conjTranspose (D.fourier b z) * D.fourier a z).trace.re :=
  (polar_hasSum D e a b).tsum_eq.symm

theorem trace_polar (x : Edge n → Signed G) :
    traceSum D x = polar D (path x) (x (close n)) := by
  unfold traceSum
  simp_rw [path_trace]
  exact (polar_hasSum D e _ _).tsum_eq

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem trace_cost (x : Edge n → Signed G) :
    traceSum D x = Paper.cost D (path x + x (close n)) - Paper.cost D (path x) -
      Paper.cost D (x (close n)) := by
  rw [trace_polar D e,Paper.cost_eq,Paper.cost_eq,Paper.cost_eq]
  rfl

end RingPaper
