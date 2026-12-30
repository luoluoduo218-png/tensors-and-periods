import Conv.Decay
import Axis.Measure

/-! Literal integral against dt times probability on the Galois group.
The pointwise integrals exist even outside the compact effective cone. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Real Finset Quantitative RimEuler
open ATG.Cycle.Fine.Analytic

namespace RingPaper

theorem unbalance (f g : Line) (t y : ℝ) :
    f.val y * g.val (t-y) = exp (-(t/2)) * (balance f.val y * balance g.val (t-y)) := by
  rw [balance,balance]
  have e : exp (-(t/2)) * (exp (y/2) * exp ((t-y)/2)) = 1 := by
    rw [← exp_add,← exp_add,show -(t/2) + (y/2+(t-y)/2) = 0 by ring,exp_zero]
  calc
    _ = (exp (-(t/2)) * (exp (y/2) * exp ((t-y)/2))) * (f.val y * g.val (t-y)) :=
      by rw [e, one_mul]
    _ = _ := by ring

theorem line_integrable (f g : Line) (t : ℝ) :
    Integrable (fun y => f.val y * g.val (t-y)) := by
  have a := integrable_step f g 0 t
  rw [iteratedDeriv_zero] at a
  simp_rw [unbalance]
  exact a.const_mul _

variable {G : Type} [Group G] [Fintype G] (a b : Signed G)

theorem conv_moment {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : G) :
    moment s hs (conv a b g) =
    (Fintype.card G:ℝ)⁻¹ * ∑ j, moment s hs (a j) * moment s hs (b (j⁻¹*g)) := by
  have hi (j : G) (_ : j ∈ univ) :
      Integrable (twisted s (lineConv (a j).val (b (j⁻¹*g)).val)) :=
    Line.integral (line _ _) hs
  change (∫ x, twisted s (conv a b g).val x) = _
  rw [conv_apply]
  have e (x : ℝ) : twisted s (product a b g) x = (Fintype.card G:ℝ)⁻¹ *
      ∑ j, twisted s (lineConv (a j).val (b (j⁻¹*g)).val) x := by
    simp only [product,twisted]
    rw [mul_left_comm,Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul,integral_finset_sum _ hi]
  simp_rw [line_moment _ _ hs]

theorem average_conv {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    average G s hs (conv a b) = average G s hs a * average G s hs b := by
  have reindex (j : G) : ∑ g, moment s hs (b (j⁻¹*g)) = ∑ g, moment s hs (b g) :=
    Equiv.sum_comp (Equiv.mulLeft j⁻¹) (fun g => moment s hs (b g))
  simp only [ATG.Cycle.Fine.Analytic.average,AddMonoidHom.coe_mk,ZeroHom.coe_mk,conv_moment _ _ hs,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,reindex,← Finset.sum_mul]
  ring

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem conv_integral (g : G) (t : ℝ) :
    Integrable (fun p : ℝ × G => (a p.2).val p.1 * (b (p.2⁻¹*g)).val (t-p.1))
      (volume.prod (dg G)) ∧
    (conv a b g).val t =
      ∫ p : ℝ × G, (a p.2).val p.1 * (b (p.2⁻¹*g)).val (t-p.1) ∂volume.prod (dg G) := by
  obtain ⟨i,e⟩ := dt_dg
    (F:=fun p : ℝ × G => (a p.2).val p.1 * (b (p.2⁻¹*g)).val (t-p.1))
    (fun j => (smooth a j).continuous.mul ((smooth b (j⁻¹*g)).continuous.comp
      ((continuous_const (y:=t)).sub continuous_id)))
    (fun j => line_integrable (a j) (b (j⁻¹*g)) t)
  exact ⟨i, by rw [conv_apply]; exact e.symm⟩

theorem mu_conv : Paper.mu (conv a b) = Paper.mu a * Paper.mu b := by
  unfold Paper.mu
  rw [← (masses_prod _).1,← (masses_prod _).1,← (masses_prod _).1]
  exact average_conv _ _ _

theorem nu_conv : Paper.nu (conv a b) = Paper.nu a * Paper.nu b := by
  unfold Paper.nu
  rw [← (masses_prod _).2,← (masses_prod _).2,← (masses_prod _).2]
  exact average_conv _ _ _

end RingPaper
