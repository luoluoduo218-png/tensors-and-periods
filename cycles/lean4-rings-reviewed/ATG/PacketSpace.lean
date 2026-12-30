import ATG.Jet

/-! The image of the signed transform with a quotient norm.
The only analytic input here is a finite spectral sum bound on jets. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}

structure Control (D : Spectrum G Ω) where
  k : ℕ
  C : ℝ
  nn : 0 ≤ C
  estimate : ∀ (a : Signed G) (r : ℝ), Jet k a r → ∀ s : Finset Ω,
    ∑ z ∈ s, Spectral.hs (D.fourier a z)^2 ≤ (C*r)^2

namespace Control
variable (B : Control D)

def Space (_B : Control D) := ↥(LinearMap.range D.fourier)

instance group : AddCommGroup B.Space := inferInstanceAs (AddCommGroup ↥(LinearMap.range D.fourier))
instance module : Module ℝ B.Space := inferInstanceAs (Module ℝ ↥(LinearMap.range D.fourier))

def raw : B.Space →ₗ[ℝ] D.Array := (LinearMap.range D.fourier).subtype
def project : Signed G →ₗ[ℝ] B.Space := D.fourier.rangeRestrict

theorem inject : Function.Injective B.raw := Subtype.val_injective

@[simp] theorem rep (a : Signed G) : B.raw (B.project a) = D.fourier a := rfl

def prices (v : B.Space) := {r : ℝ | ∃ a, B.project a = v ∧ Jet B.k a r}
instance size : Norm B.Space := ⟨fun x => sInf (B.prices x)⟩

theorem available (x : B.Space) : (B.prices x).Nonempty := by
  obtain ⟨a,h⟩ := (show ∃ a, D.fourier a = B.raw x from
    (show ↥(LinearMap.range D.fourier) from x).property)
  obtain ⟨r,u⟩ := bounds a B.k
  exact ⟨r,a,B.inject h,u⟩

theorem floor (x : B.Space) : 0 ∈ lowerBounds (B.prices x) := by
  rintro r ⟨a,_,h⟩
  exact h.1

theorem nonneg (x : B.Space) : 0 ≤ ‖x‖ :=
  le_csInf (B.available x) (B.floor x)

theorem cost {a : Signed G} {r : ℝ} (h : Jet B.k a r) : ‖B.project a‖ ≤ r :=
  csInf_le ⟨0,B.floor _⟩ ⟨a,rfl,h⟩

theorem cheaper (x : B.Space) {t : ℝ} (ht : ‖x‖ < t) :
    ∃ a r, B.project a = x ∧ Jet B.k a r ∧ r < t := by
  obtain ⟨r,⟨a,e,h⟩,u⟩ := exists_lt_of_csInf_lt (B.available x) ht
  exact ⟨a,r,e,h,u⟩

theorem triangle (x y : B.Space) : ‖x+y‖ ≤ ‖x‖ + ‖y‖ := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨a,r,rfl,u,hr⟩ := B.cheaper x (lt_add_of_pos_right _ (half_pos h))
  obtain ⟨b,s,rfl,v,hs⟩ := B.cheaper y (lt_add_of_pos_right _ (half_pos h))
  rw [← map_add]
  exact (B.cost (u.add v)).trans (by linarith)

theorem scaled (c : ℝ) (x : B.Space) : ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
  by_cases hc : c = 0
  · subst c
    simpa using (B.cost (a:=0) Jet.zero)
  have p := norm_pos_iff.mpr hc
  rw [mul_comm,← div_le_iff₀ p]
  apply le_csInf (B.available x)
  rintro r ⟨a,rfl,h⟩
  rw [div_le_iff₀ p,mul_comm,← map_smul]
  exact B.cost (h.scale c)

theorem scale (c : ℝ) (x : B.Space) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  apply le_antisymm (B.scaled c x)
  by_cases hc : c = 0
  · subst c
    rw [norm_zero,zero_mul]
    exact B.nonneg _
  have e := B.scaled c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc,norm_inv,← div_eq_inv_mul] at e
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mp e

theorem square (x : B.Space) (s : Finset Ω) :
    ∑ z ∈ s, Spectral.hs (B.raw x z)^2 ≤ (B.C * ‖x‖)^2 := by
  let t := ∑ z ∈ s, Spectral.hs (B.raw x z)^2
  suffices h : √t ≤ B.C * ‖x‖ by
    simpa [Real.sq_sqrt (show 0 ≤ t from sum_nonneg fun _ _ => sq_nonneg _)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rcases B.nn.eq_or_lt with e|p
  · obtain ⟨r,a,h,m⟩ := B.available x
    have w := B.estimate a r m s
    rw [← B.rep,h,← e,zero_mul] at w
    rw [← e,zero_mul]
    exact Real.sqrt_le_iff.mpr ⟨le_rfl,w⟩
  rw [mul_comm,← div_le_iff₀ p]
  apply le_csInf (B.available x)
  rintro r ⟨a,h,m⟩
  rw [div_le_iff₀ p,mul_comm]
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg p.le m.1,by unfold t; rw [← h,B.rep]; exact B.estimate a r m s⟩

theorem definite (x : B.Space) : ‖x‖ = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply B.inject
    rw [map_zero]
    ext z i j : 3
    have e := B.square x {z}
    simp only [sum_singleton,h,mul_zero,zero_pow (by decide : 2 ≠ 0),Spectral.square] at e
    have q : ‖B.raw x z i j‖^2 ≤ 0 := by
      refine le_trans ?_ e
      exact (single_le_sum (f:= fun l => ‖B.raw x z i l‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)).trans
        (single_le_sum (f:= fun i => ∑ j, ‖B.raw x z i j‖^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
    exact norm_eq_zero.mp (by nlinarith)
  · rintro rfl
    apply le_antisymm _ (B.nonneg 0)
    simpa using (B.cost (a:=0) Jet.zero)

def core : NormedSpace.Core ℝ B.Space where
  norm_nonneg := B.nonneg
  norm_triangle := B.triangle
  norm_smul := B.scale
  norm_eq_zero_iff := B.definite

instance normed : NormedAddCommGroup B.Space := NormedAddCommGroup.ofCore B.core
instance spaceNorm : NormedSpace ℝ B.Space := NormedSpace.ofCore B.core

def family : Spectral.Family B.Space Ω where
  dim := D.dim
  A z := (LinearMap.proj z).comp B.raw
  K := B.C
  k0 := B.nn
  energy := B.square

abbrev P := B.project.toAddMonoidHom

def packets [MeasurableSpace G] [MeasurableSingletonClass G] :
    PacketIntegral (seam G) B.P B.family where
  exponent := D.point
  rep := D.rep
  entry a ha z i j := D.on_cut a ha z i j

end Control
end ATG.Cycle.Fine.Analytic
