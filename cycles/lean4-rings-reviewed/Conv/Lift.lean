import Conv.Polar

/-! Probability, path convolution and old spectral types under inflation.
No chosen system of representatives and no arithmetic hypotheses. -/
set_option autoImplicit false
noncomputable section
open Finset RimEuler Quantitative
open ATG.Cycle.Fine.Analytic
open ATG.Cycle (Edge)
open ATG.Cycle.Fine (atEdge)
namespace RingPaper

variable {H G Ω Γ : Type} [Group H] [Group G] (π : H →* G)

def liftSigned (a : Signed G) : Signed H := fun h => a (π h)

theorem lift_add (a b : Signed G) :
    liftSigned π (a+b) = liftSigned π a + liftSigned π b := rfl

theorem lift_zero : liftSigned π 0 = 0 := rfl

theorem lift_nonneg (a : Signed G) (ha : ∀ g t, 0 ≤ (a g).val t) :
    ∀ h t, 0 ≤ (liftSigned π a h).val t := fun h t => ha (π h) t

theorem lift_cut (a : Signed G) (ha : Cut a) : Cut (liftSigned π a) :=
  fun h => ha (π h)

theorem lift_comp {K : Type} [Group K] (σ : G →* K) (a : Signed K) :
    liftSigned π (liftSigned σ a) = liftSigned (σ.comp π) a := rfl

variable [Fintype H] [Fintype G] (hπ : Function.Surjective π)
include hπ

theorem lift_mean {V : Type} [AddCommGroup V] [Module ℝ V] (f : G → V) :
    (Fintype.card H:ℝ)⁻¹ • (∑ h, f (π h)) = (Fintype.card G:ℝ)⁻¹ • (∑ g, f g) := by
  have h (g : G) : ∑ h, f (π h * g) = ∑ h, f (π h) := by
    obtain ⟨k,rfl⟩ := hπ g
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight k) (fun h => f (π h))
  have g (k : H) : ∑ t, f (π k * t) = ∑ t, f t := Equiv.sum_comp (Equiv.mulLeft (π k)) f
  have e : (Fintype.card G:ℝ) • (∑ h, f (π h)) = (Fintype.card H:ℝ) • (∑ g, f g) := by
    have E := Finset.sum_comm (s := univ) (t := univ) (f := fun g k => f (π k * g))
    simpa only [h,g,Finset.sum_const,card_univ,Nat.cast_smul_eq_nsmul] using E
  have hg : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply smul_right_injective _ hg
  dsimp only
  rw [smul_comm,e,inv_smul_smul₀ hh,smul_inv_smul₀ hg]

theorem lift_mean_real (f : G → ℝ) :
    (Fintype.card H:ℝ)⁻¹ * (∑ h, f (π h)) = (Fintype.card G:ℝ)⁻¹ * (∑ g, f g) :=
  lift_mean π hπ f

theorem lift_mean_complex (f : G → ℂ) :
    (Fintype.card H:ℂ)⁻¹ * (∑ h, f (π h)) = (Fintype.card G:ℂ)⁻¹ * (∑ g, f g) := by
  simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast] using lift_mean π hπ f

theorem lift_average (a : Signed G) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    average H r hr (liftSigned π a) = average G r hr a :=
  lift_mean_real π hπ (fun g => moment r hr (a g))

theorem conv_lift (a b : Signed G) :
    conv (liftSigned π a) (liftSigned π b) = liftSigned π (conv a b) := by
  funext h
  apply Subtype.ext
  funext x
  simp only [liftSigned,conv_apply,product,map_mul,map_inv]
  exact lift_mean_real π hπ (fun j => lineConv (a j).val (b (j⁻¹ * π h)).val x)

theorem chain_lift (e : ℕ → Signed G) (k : ℕ) :
    chain (fun j => liftSigned π (e j)) k = liftSigned π (chain e k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chain,chain,ih,conv_lift π hπ]

theorem path_lift {n : ℕ} (x : Edge n → Signed G) :
    path (fun i => liftSigned π (x i)) = liftSigned π (path x) := by
  have he : atEdge (fun i => liftSigned π (x i)) = fun j => liftSigned π (atEdge x j) := by
    funext j
    simp only [atEdge]
    split <;> rfl
  rw [path,he,chain_lift π hπ]
  rfl

theorem lift_matrix {m n : ℕ} (ρ : G →* ATG.Spectral.Mat m) (σ : H →* ATG.Spectral.Mat n)
    (hd : n = m) (hr : HEq σ (ρ.comp π)) (f : G → ℂ) :
    HEq ((Fintype.card H:ℝ)⁻¹ • ∑ h, f (π h) • σ h⁻¹)
      ((Fintype.card G:ℝ)⁻¹ • ∑ g, f g • ρ g⁻¹) := by
  subst n
  rw [eq_of_heq hr]
  simp only [MonoidHom.comp_apply,map_inv,heq_eq_eq]
  exact lift_mean π hπ (fun j => f j • ρ j⁻¹)

theorem fourier_lift (D : Spectrum G Ω) (E : Spectrum H Γ) (z : Ω) (w : Γ)
    (hd : E.dim w = D.dim z) (hf : E.freq w = D.freq z)
    (hr : HEq (E.rep w) ((D.rep z).comp π)) (a : Signed G) :
    HEq (E.fourier (liftSigned π a) w) (D.fourier a z) := by
  rw [matrix_coeff,matrix_coeff,show E.point w = D.point z by rw [Spectrum.point,Spectrum.point,hf]]
  exact lift_matrix π hπ (D.rep z) (E.rep w) hd hr (fun g => coeff (D.point z) (a g))

variable [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace G] [MeasurableSingletonClass G]

theorem lift_mu (a : Signed G) : Paper.mu (liftSigned π a) = Paper.mu a := by
  unfold Paper.mu
  rw [← (masses_prod _).1,← (masses_prod _).1]
  exact lift_average π hπ _ _

theorem lift_nu (a : Signed G) : Paper.nu (liftSigned π a) = Paper.nu a := by
  unfold Paper.nu
  rw [← (masses_prod _).2,← (masses_prod _).2]
  exact lift_average π hπ _ _

end RingPaper
