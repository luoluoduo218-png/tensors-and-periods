import ATG.Periods
import Mathlib.Tactic.Module

/-! Actual residual of the potential equation after the first jet has been fixed. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ATG.Periods

theorem prescribe (o : Four) (s₀ : Six) (D : Four → Six →L[ℝ] Four)
    (α ρ : Four → Four) (Φ : Four × Six → Two)
    (hΦ : Φ (o,s₀) = 0)
    (hd : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ D x)
    (ha : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ α x)
    (hr : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ ∞ ρ x)
    (hs : ∀ᶠ z in 𝓝 (o,s₀), ContDiffAt ℝ ∞ Φ z)
    (ker : ∀ s, fderiv ℝ (fun t => Φ (o,t)) s₀ s = 0 → D o s = 0 → s = 0) :
    ∃ (c : Four) (S : Four → Six), S o = s₀ ∧ ∀ᶠ x in 𝓝 o,
      D x (S x) = (2 : ℝ) • (α x + c) + ρ x ∧ Φ (x,S x) = 0 ∧ ContDiffAt ℝ ∞ S x := by
  let c := (1/2 : ℝ) • (D o s₀ - ρ o) - α o
  let rhs := fun x => (2 : ℝ) • (α x + c) + ρ x
  let U := fun z : Four × Six => D z.1 z.2 - rhs z.1
  have hu : U (o,s₀) = 0 := by
    change D o s₀ - ((2 : ℝ) • (α o + c) + ρ o) = 0
    unfold c
    module
  have fst : Tendsto Prod.fst (𝓝 (o,s₀)) (𝓝 o) := continuous_fst.continuousAt
  have sm : ∀ᶠ z in 𝓝 (o,s₀), ContDiffAt ℝ ∞ U z := by
    filter_upwards [fst.eventually hd, fst.eventually ha, fst.eventually hr] with z d a r
    have h : ContDiffAt ℝ ∞ rhs z.1 :=
      ((a.add contDiffAt_const).const_smul (2:ℝ)).add r
    exact ((d.comp z contDiffAt_id.fst).clm_apply contDiffAt_id.snd).sub
      (h.comp z contDiffAt_id.fst)
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have du := (sm.self_of_nhds.differentiableAt h1).hasFDerivAt
  have dv := (hs.self_of_nhds.differentiableAt h1).hasFDerivAt
  have fix := hasFDerivAt_prodMk_right (𝕜 := ℝ) o s₀
  have d1 := (du.comp s₀ fix).unique ((D o).hasFDerivAt.sub_const (rhs o))
  have d2 := (dv.comp s₀ fix).fderiv
  have hker (s : Six) (b : fderiv ℝ Φ (o,s₀) (0,s) = 0)
      (d : fderiv ℝ U (o,s₀) (0,s) = 0) : s = 0 := by
    apply ker
    · change fderiv ℝ (Φ ∘ fun t => (o,t)) s₀ s = 0
      rw [d2]
      exact b
    rw [← d1]
    exact d
  obtain ⟨S,hS,h⟩ := sixEquations U Φ (o,s₀) hu hΦ sm hs _ _ du dv hker
  exact ⟨c,S,hS,h.mono fun x hx => ⟨sub_eq_zero.mp hx.1,hx.2⟩⟩
end ATG.Periods
