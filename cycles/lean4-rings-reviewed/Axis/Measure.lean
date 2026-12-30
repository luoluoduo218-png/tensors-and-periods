import Axis.Widths
import Axis.Sides
import Pad.Book
import ATG.Real

/-! Vol. I L670–699 and L8072–8088. Probability on the finite Galois
group, inverse matrices, exponential at 1/2+iγ and both end masses. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
open Quantitative MeasureTheory

def side (X : Div n L M) : Side n → Signed G
  | .inl e => X.rim e
  | .inr j => X.chord j

variable [MeasurableSpace G] [MeasurableSingletonClass G]
   (D : Spectrum G Ω) (x : Signed G)

def transform (z : Ω) : ATG.Spectral.Mat (D.dim z) :=
  fun i j => ∫ p : ℝ × G, Complex.exp (D.point z * p.1) *
    (x p.2).val p.1 * (D.rep z p.2)⁻¹ i j ∂volume.prod (dg G)

omit [MeasurableSingletonClass G] in
theorem original_integral (z : Ω) :
    transform D x z = bookFourier D (balancedTest x) z := by
  ext i j : 2
  unfold transform bookFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have e : Complex.I * D.freq z * (p.1:ℂ) + ((p.1/2:ℝ) : ℂ) = D.point z * p.1 := by
    rw [← phase,Complex.ofReal_div,Complex.ofReal_ofNat,Spectrum.point]
    ring
  simp only [balancedTest,balance,Complex.ofReal_mul,Complex.ofReal_exp,← e,Complex.exp_add]
  ring

theorem transform_eq : transform D x = D.fourier x := by
  funext z
  rw [original_integral,book_packet D (input_decay x),packet_balanced]

def cost := (1:ℝ)/2 * ∑' z, ATG.Spectral.hs (transform D x z)^2

theorem cost_eq : cost D x = quadratic D x := by
  rw [cost,transform_eq,quadratic]
  ring

def mu := ∫ p : ℝ × G, (x p.2).val p.1 ∂volume.prod (dg G)
def nu := ∫ p : ℝ × G, Real.exp p.1 * (x p.2).val p.1 ∂volume.prod (dg G)

def adjusted (X : Div n L M) (i : Edge n) :=
  (∑ v, (L.places M).β v * X.unary i v) +
  ∑ s : Side n, ((if first s = i then mu (side X s) else 0) +
      (if second s = i then nu (side X s) else 0))

theorem arm_charge (e i : Edge n) :
    ((if first (.inl e) = i then mu x else 0) +
     (if second (.inl e) = i then nu x else 0)) =
    ((if e = i then src (seam G) e x else 0) +
     (if after n e = i then dst (seam G) e x else 0)) := by
  have a := rim_order e
  have m : mu x = (seam G).μ x := (masses_prod x).1.symm
  have d : nu x = (seam G).ν x := (masses_prod x).2.symm
  unfold src dst
  split at a
  · rename_i h
    obtain ⟨r,s⟩ := Prod.mk.inj a
    rw [if_pos h,if_pos h,r,s,m,d,add_comm]
  · rename_i h
    obtain ⟨r,s⟩ := Prod.mk.inj a
    rw [if_neg h,if_neg h,r,s,m,d]

theorem adjusted_eq (X : Div n L M) : adjusted X = width X := by
  funext i
  rw [all_incident,adjusted,Fintype.sum_sum_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun e _ => arm_charge (X.rim e) e i
  · refine sum_congr rfl fun j _ => ?_
    have p : first (.inr j) = i ↔ i.val = 0 := eq_comm.trans Fin.ext_iff
    have q : second (.inr j) = i ↔ i.val = j.val+2 := eq_comm.trans Fin.ext_iff
    simp only [p,q,(masses_prod (X.chord j)).1,(masses_prod (X.chord j)).2]
    rfl

end Paper

end RimEuler
