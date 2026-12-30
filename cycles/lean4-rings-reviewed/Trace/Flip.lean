import Axis.Measure
import Trace.Absolute

/-! Vol. I L1928–1953. Swapping the variables acts on the thickness,
not merely on its packet. No compact-support or sign restriction is used. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix Real MeasureTheory ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open scoped ComplexConjugate
namespace RingPaper
variable {G Ω : Type} [Group G]

theorem balance_reverse (f : ℝ → ℝ) :
    balance (fun t => exp (-t) * f (-t)) = fun t => balance f (-t) := by
  funext t
  rw [balance,balance,← mul_assoc,← Real.exp_add]
  ring_nf

theorem rapid_reverse {f : ℝ → ℝ} (hf : Rapid f) :
    Rapid (fun t => exp (-t) * f (-t)) := by
  obtain ⟨s,a,h,q⟩ := hf
  refine ⟨contDiff_id.neg.exp.mul (s.comp contDiff_id.neg),a,h,?_⟩
  intro n
  obtain ⟨B,b,k⟩ := q n
  refine ⟨B,b,fun t => ?_⟩
  rw [balance_reverse,iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul]
  simpa only [abs_neg] using k (-t)

def flip (a : Signed G) : Signed G :=
  fun g => ⟨fun t => exp (-t) * (a g⁻¹).val (-t),rapid_reverse (a g⁻¹).property⟩

theorem flip_apply (a : Signed G) (g : G) (t : ℝ) :
    (flip a g).val t = exp (-t) * (a g⁻¹).val (-t) := rfl

theorem balance_flip (a : Signed G) (g : G) (t : ℝ) :
    balance (flip a g).val t = balance (a g⁻¹).val (-t) :=
  congrFun (balance_reverse _) _

theorem flip_flip (a : Signed G) : flip (flip a) = a := by
  funext g
  apply Subtype.ext
  funext t
  rw [flip_apply,flip_apply,inv_inv,neg_neg,← mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]

variable [Fintype G]

theorem mu_flip (a : Signed G) : (seam G).μ (flip a) = (seam G).ν a := by
  simp only [seam,Analytic.average,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g
  change (∫ t, twisted 0 (flip a g).val t) = ∫ t, twisted 1 (a g⁻¹).val t
  rw [← integral_neg_eq_self (twisted 1 (a g⁻¹).val) volume]
  simp only [twisted,flip_apply,zero_mul,Real.exp_zero,one_mul]

theorem nu_flip (a : Signed G) : (seam G).ν (flip a) = (seam G).μ a := by
  rw [← mu_flip,flip_flip]

omit [Fintype G] in
theorem flip_factor (D : Spectrum G Ω) (z : Ω) (t : ℝ) :
    Complex.exp (↑(-t:ℝ)) * Complex.exp (D.point z * ↑t) =
      conj (Complex.exp (D.point z * ↑(-t:ℝ))) := by
  have q : conj (D.point z) = 1 - D.point z := by
    apply Complex.ext <;> simp [Spectrum.point]
    ring
  rw [← Complex.exp_add,← Complex.exp_conj,map_mul,q,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring

omit [Fintype G] in
theorem flip_signal (D : Spectrum G Ω) (a : Signed G) (z : Ω)
    (i j : Fin (D.dim z)) (g : G) (t : ℝ) :
    D.signal z i j (flip a) g t = conj (D.signal z j i a g⁻¹ (-t)) := by
  simp only [Spectrum.signal,flip_apply,wave,Matrix.smul_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,inv_inv,map_mul,Complex.conj_ofReal]
  rw [D.adj,conjTranspose_apply,Complex.star_def,← flip_factor]
  ring

theorem fourier_flip (D : Spectrum G Ω) (a : Signed G) (z : Ω) :
    D.fourier (flip a) z = (D.fourier a z)ᴴ := by
  ext i j
  rw [conjTranspose_apply,Spectrum.matrix,Spectrum.matrix,star_smul,star_trivial,star_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g
  change _ = star (∫ t, D.signal z j i a g⁻¹ t)
  rw [Complex.star_def,← integral_conj,← integral_neg_eq_self
    (fun t => conj (D.signal z j i a g⁻¹ t)) volume]
  exact integral_congr_ae (Filter.Eventually.of_forall (flip_signal D a z i j g))

theorem energy_flip (D : Spectrum G Ω) (a : Signed G) :
    quadratic D (flip a) = quadratic D a := by
  simp only [quadratic,fourier_flip,ATG.Spectral.adjoint]

theorem packetNorm_flip (D : Spectrum G Ω) (a : Signed G) :
    packetNorm D (flip a) = packetNorm D a := by
  simp only [packetNorm,fourier_flip,ATG.Spectral.adjoint]

open RimEuler Quantitative
variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem flip_masses (a : Signed G) :
    Paper.mu (flip a) = Paper.nu a ∧ Paper.nu (flip a) = Paper.mu a :=
  ⟨(masses_prod _).1.symm.trans ((mu_flip a).trans (masses_prod a).2),
   (masses_prod _).2.symm.trans ((nu_flip a).trans (masses_prod a).1)⟩

theorem flip_transform (D : Spectrum G Ω) (a : Signed G) (z : Ω) :
    Paper.transform D (flip a) z = (Paper.transform D a z)ᴴ := by
  rw [Paper.transform_eq, Paper.transform_eq, fourier_flip]

theorem flip_cost (D : Spectrum G Ω) (a : Signed G) :
    Paper.cost D (flip a) = Paper.cost D a := by
  rw [Paper.cost_eq, Paper.cost_eq, energy_flip]

end RingPaper
