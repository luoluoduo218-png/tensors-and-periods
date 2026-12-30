import Conv.Fourier
import ATG.Artin
import Mathlib.RepresentationTheory.Character

/-! Quotient pullbacks vanish at the new types. The diagonal character
identity suffices: the commuting endomorphisms have dimension one. -/
set_option autoImplicit false
noncomputable section

open Finset Module ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields

namespace RingPaper
variable {H G Ω : Type} [Group H] [Group G] {m : ℕ}

def linearRep (ρ : H →* ATG.Spectral.Mat m) : Representation ℂ H (Fin m → ℂ) where
  toFun g := (ρ g).toLin'
  map_one' := by simp; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

theorem linearRep_char (ρ : H →* ATG.Spectral.Mat m) (g : H) :
    (FDRep.of (linearRep ρ)).character g = (ρ g).trace := by
  change LinearMap.trace ℂ (Fin m → ℂ) (ρ g).toLin' = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m))]
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

variable [Fintype H]

theorem intertwiner_dim (ρ : H →* ATG.Spectral.Mat m)
    (adj : ∀ g, ρ g⁻¹ = Matrix.conjTranspose (ρ g))
    (norm : ∑ g, (ρ g).trace * star (ρ g).trace = (Fintype.card H : ℂ)) :
    finrank ℂ (Representation.linHom (linearRep ρ) (linearRep ρ)).invariants = 1 := by
  letI : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let V := FDRep.of (linearRep ρ)
  have h := FDRep.average_char_eq_finrank_invariants
    (FDRep.of (Representation.linHom V.ρ V.ρ))
  have c (g : H) : (FDRep.of (Representation.linHom V.ρ V.ρ)).character g =
      (ρ g).trace * star (ρ g).trace := by
    rw [FDRep.char_linHom]
    dsimp [V]
    rw [linearRep_char,linearRep_char,adj,Matrix.trace_conjTranspose,mul_comm]
    rfl
  simp_rw [c] at h
  rw [norm,smul_eq_mul,invOf_mul_self] at h
  have h' : (finrank ℂ (Representation.linHom (linearRep ρ) (linearRep ρ)).invariants : ℂ) = 1 :=
    h.symm
  exact_mod_cast h'

def ScalarCommutant (ρ : H →* ATG.Spectral.Mat m) :=
  ∀ P : ATG.Spectral.Mat m, (∀ h, ρ h * P = P * ρ h) → ∃ c : ℂ, P = c • (1 : ATG.Spectral.Mat m)

theorem schur_of_orth (ρ : H →* ATG.Spectral.Mat m)
    (adj : ∀ g, ρ g⁻¹ = Matrix.conjTranspose (ρ g))
    (norm : ∑ g, (ρ g).trace * star (ρ g).trace = (Fintype.card H : ℂ)) :
    ScalarCommutant ρ := by
  let S := (Representation.linHom (linearRep ρ) (linearRep ρ)).invariants
  have mem (P : ATG.Spectral.Mat m) (hP : ∀ h, ρ h * P = P * ρ h) : P.toLin' ∈ S := by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    rw [Representation.linHom_apply]
    change (ρ g).toLin' ∘ₗ P.toLin' ∘ₗ (ρ g⁻¹).toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,← mul_assoc,hP,
      mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  intro P hP
  by_cases h : (1 : ATG.Spectral.Mat m) = 0
  · exact ⟨0, by rw [zero_smul,← one_mul P,h,zero_mul]⟩
  let E : S := ⟨(1 : ATG.Spectral.Mat m).toLin', mem 1 (fun _ => by rw [one_mul,mul_one])⟩
  have ne : E ≠ 0 := by
    intro e
    apply h
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact congrArg Subtype.val e
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' E ne).mp
    (intertwiner_dim ρ adj norm) ⟨P.toLin',mem P hP⟩
  refine ⟨c,Matrix.toLin'.injective ?_⟩
  rw [map_smul]
  exact (congrArg Subtype.val hc).symm

open scoped Classical

theorem kernel_sum_zero (ρ : H →* ATG.Spectral.Mat m) (π : H →* G)
    (hs : ScalarCommutant ρ) (hnew : ∃ h, π h = 1 ∧ ρ h ≠ 1) :
    (∑ k : π.ker, ρ k.val) = 0 := by
  have comm (h : H) : ρ h * (∑ k : π.ker, ρ k.val) = (∑ k : π.ker, ρ k.val) * ρ h := by
    rw [Finset.mul_sum,Finset.sum_mul]
    let e := (MulAut.conjNormal (H := π.ker) h).toEquiv
    refine Eq.trans ?_ (Equiv.sum_comp e (fun k : π.ker => ρ k.val * ρ h))
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = ρ ((MulAut.conjNormal h k).val) * ρ h
    rw [MulAut.conjNormal_apply,← map_mul,← map_mul,inv_mul_cancel_right]
  obtain ⟨c,hc⟩ := hs _ comm
  obtain ⟨h,hh,ne⟩ := hnew
  have inv : ρ h * (∑ k : π.ker, ρ k.val) = ∑ k : π.ker, ρ k.val := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨h,hh⟩ : π.ker)) (fun k : π.ker => ρ k.val)
  rw [hc,Matrix.mul_smul,mul_one] at inv
  rw [hc,show c = 0 from by_contra fun h0 => ne (smul_right_injective _ h0 inv),zero_smul]

theorem fourier_pull_fixed (D : Spectrum H Ω) (π : H →* G) (z : Ω)
    (a : Signed G) (k : π.ker) :
    D.rep z k.val * D.fourier (fun h => a (π h)) z = D.fourier (fun h => a (π h)) z := by
  rw [matrix_coeff,Matrix.mul_smul,Finset.mul_sum]
  congr 1
  let f (h : H) := coeff (D.point z) (a (π h)) • D.rep z h⁻¹
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight k.val⁻¹) f)
  refine Finset.sum_congr rfl fun h _ => ?_
  change _ = f (h*k.val⁻¹)
  have hk : π k.val = 1 := k.property
  simp only [f,Matrix.mul_smul,map_mul,map_inv,hk,inv_one,mul_one,
    _root_.mul_inv_rev,inv_inv]

theorem fourier_new_of_schur (D : Spectrum H Ω) (π : H →* G) (z : Ω)
    (hs : ScalarCommutant (D.rep z)) (hnew : ∃ h, π h = 1 ∧ D.rep z h ≠ 1) (a : Signed G) :
    D.fourier (fun h => a (π h)) z = 0 := by
  have e := congrArg (· * D.fourier (fun h => a (π h)) z) (kernel_sum_zero (D.rep z) π hs hnew)
  simp only [Finset.sum_mul,fourier_pull_fixed,Finset.sum_const,card_univ,zero_mul,
    ← Nat.cast_smul_eq_nsmul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem fourier_new_type (D : Spectrum H Ω) (π : H →* G) (z : Ω)
    (norm : ∑ h, (D.rep z h).trace * star (D.rep z h).trace = (Fintype.card H : ℂ))
    (hnew : ∃ h, π h = 1 ∧ D.rep z h ≠ 1) (a : Signed G) :
    D.fourier (fun h => a (π h)) z = 0 :=
  fourier_new_of_schur D π z (schur_of_orth (D.rep z) (D.adj z) norm) hnew a

open NumberField

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype J] {U : Models K J}

theorem fourier_new_occurrence (F : U.Continuation) (π : Gal K →* G) (z : F.Occurrence)
    (hnew : ∃ h, π h = 1 ∧ F.spectrum.rep z h ≠ 1) (a : Signed G) :
    F.spectrum.fourier (fun h => a (π h)) z = 0 := by
  refine fourier_new_type F.spectrum π z ?_ hnew a
  simpa using U.orth z.1 z.1

end RingPaper
