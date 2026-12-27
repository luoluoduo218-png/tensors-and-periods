import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real smooth local realization, after a chart and a local period equation
have been supplied. We use six coordinates on Sym₃(ℝ), split as 4+2. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ATG.Periods
section Inversion
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Smoothness at *all* nearby points of the inverse, including order ∞.
A single ContDiffAt ∞ at the initial point would not suffice. -/
theorem smoothInverse (f : X → X) (p : X) (A : X ≃L[ℝ] X)
    (hs : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z)
    (hd : HasFDerivAt f (A : X →L[ℝ] X) p) :
    ∃ g : X → X, g (f p) = p ∧
      ∀ᶠ y in 𝓝 (f p), f (g y) = y ∧ ContDiffAt ℝ ∞ g y := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hp := hs.self_of_nhds
  let e := hp.toPartialHomeomorph f hd h1
  have hsrc : p ∈ e.source := hp.mem_toPartialHomeomorph_source hd h1
  have htar : f p ∈ e.target := e.map_source hsrc
  have inv : e.symm (f p) = p := e.left_inv hsrc
  have dd : ContinuousAt (fderiv ℝ f) p :=
    (hp.fderiv_right (m := 0) (by simp)).continuousAt
  have near : ∀ᶠ z in 𝓝 p, fderiv ℝ f z ∈
      Set.range (fun u : X ≃L[ℝ] X => (u : X →L[ℝ] X)) :=
    dd (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A,hd.fderiv.symm⟩)
  have hc : Tendsto e.symm (𝓝 (f p)) (𝓝 p) := by
    simpa only [inv] using (e.continuousAt_symm htar).tendsto
  refine ⟨e.symm, inv, ?_⟩
  filter_upwards [e.open_target.mem_nhds htar, hc.eventually near, hc.eventually hs]
    with y hy he hsm
  obtain ⟨B,hB⟩ := he
  have der : HasFDerivAt f (B : X →L[ℝ] X) (e.symm y) := by
    change (B : X →L[ℝ] X) = _ at hB
    rw [hB]
    exact (hsm.differentiableAt h1).hasFDerivAt
  exact ⟨e.right_inv hy, e.contDiffAt_symm hy der hsm⟩
end Inversion

section System
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem solve (G : E × F → F) (p : E × F) (zero : G p = 0)
    (hs : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ G z)
    (L : E × F →L[ℝ] F) (hd : HasFDerivAt G L p)
    (trivialKernel : ∀ u, L (0, u) = 0 → u = 0) :
    ∃ s : E → F, s p.1 = p.2 ∧
      ∀ᶠ x in 𝓝 p.1, G (x,s x) = 0 ∧ ContDiffAt ℝ ∞ s x := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  let f : E × F → E × F := fun z => (z.1,G z)
  let M := (ContinuousLinearMap.fst ℝ E F).prod L
  have inj : Function.Injective M := by
    intro x y h
    have h₁ : x.1 = y.1 := (congrArg Prod.fst h : (M x).1 = (M y).1)
    have h₂ : L x = L y := congrArg Prod.snd h
    apply Prod.ext h₁
    apply sub_eq_zero.mp
    apply trivialKernel
    have e : (0,x.2-y.2) = x-y := Prod.ext (sub_eq_zero.mpr h₁).symm rfl
    rw [e, map_sub, h₂, sub_self]
  have onto : Function.Surjective M :=
    (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp inj
  let A := (LinearEquiv.ofBijective M.toLinearMap ⟨inj,onto⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (A : E × F →L[ℝ] E × F) p :=
    hasFDerivAt_fst.prodMk hd
  have smooth : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z :=
    hs.mono fun _ hz => contDiffAt_id.fst.prodMk hz
  obtain ⟨g,hg,ns⟩ := smoothInverse f p A smooth df
  have fp : f p = (p.1,0) := by simp [f,zero]
  rw [fp] at hg ns
  let j : E → E × F := fun x => (x,0)
  have sj (x : E) : ContDiffAt ℝ ∞ j x := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun x => (g (j x)).2, congrArg Prod.snd hg, ?_⟩
  filter_upwards [(sj p.1).continuousAt.tendsto.eventually ns] with x hx
  have hx₁ : (g (j x)).1 = x := congrArg Prod.fst hx.1
  have hx₂ : G (g (j x)) = 0 := congrArg Prod.snd hx.1
  refine ⟨?_, (hx.2.comp x (sj x)).snd⟩
  have pair : (x, (g (j x)).2) = g (j x) := Prod.ext hx₁.symm rfl
  exact (congrArg G pair).trans hx₂
end System

abbrev Four := Fin 4 → ℝ
abbrev Two := Fin 2 → ℝ
abbrev Six := Four × Two

/-- The two residuals stand for the potential and hypersurface equations.
Only D restricted to ker B needs to be injective. -/
theorem sixEquations (U : Four × Six → Four) (Phi : Four × Six → Two)
    (p : Four × Six) (u₀ : U p = 0) (v₀ : Phi p = 0)
    (hu : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ U z)
    (hv : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ Phi z)
    (D : Four × Six →L[ℝ] Four) (B : Four × Six →L[ℝ] Two)
    (du : HasFDerivAt U D p) (dv : HasFDerivAt Phi B p)
    (ker : ∀ s, B (0,s) = 0 → D (0,s) = 0 → s = 0) :
    ∃ s : Four → Six, s p.1 = p.2 ∧ ∀ᶠ x in 𝓝 p.1,
      U (x,s x) = 0 ∧ Phi (x,s x) = 0 ∧ ContDiffAt ℝ ∞ s x := by
  obtain ⟨s,hs,h⟩ := solve (fun z => (U z,Phi z)) p (Prod.ext u₀ v₀)
    ((hu.and hv).mono fun _ hx => hx.1.prodMk hx.2) (D.prod B) (du.prodMk dv)
    (fun s e => ker s (congrArg Prod.snd e) (congrArg Prod.fst e))
  exact ⟨s,hs,h.mono fun _ hx => ⟨congrArg Prod.fst hx.1,congrArg Prod.snd hx.1,hx.2⟩⟩

end ATG.Periods
