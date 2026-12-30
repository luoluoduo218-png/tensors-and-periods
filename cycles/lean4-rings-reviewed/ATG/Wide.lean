import ATG.Cycles

/-! Upgrading individual effective lifts and wide H⁰ monotonicity to the
sequence comparison of §3. Norm control of *both* endpoint masses is
required. A bound on spectral energy alone would not give this. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ATG.Cycle
variable {I S V : Type} [Fintype I] [DecidableEq I] [AddCommGroup S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Arithmetic (I : Type) [Fintype I] [DecidableEq I] (P : S →+ V) where
  model : (I → ℝ) → (I → V) → ℝ
  regular : Continuous (Function.uncurry model)
  chi : (I → ℝ) → (I → S) → ℝ
  axis : ∀ w v x, chi w x - chi v x = model w (packet P x) - model v (packet P x)
  forest : ∀ w x i, P (x i) = 0 → chi w x = model w (packet P x)
  K : ℝ
  effective : S → Prop
  inc : I → S → I → ℝ
  small : ∀ i s, ∃ a, effective a ∧ P a = P s ∧ ‖inc i a‖ ≤ K * ‖P s‖
  sections : (I → ℝ) → (I → S) → ℝ
  wide : ∀ w x, (∀ j, K * ‖packet P x‖ < w j) → chi w x = sections w x
  mono : ∀ w x i a, effective a →
    sections w x ≤ sections (w + inc i a) (Function.update x i (x i + a))

namespace Arithmetic
variable {P : S →+ V} (H : Arithmetic I P)

def correction (x : I → S) := H.chi 0 x - H.model 0 (packet P x)

def data : WidthData P H.correction where
  model := H.model
  regular := H.regular
  chi := H.chi
  shift := by
    intro w x
    unfold correction
    linarith only [H.axis w 0 x]
  forest := H.forest
  compareWide := by
    intro x y i hx hy
    choose a ha pa ma using fun k => H.small i (x k i)
    choose b hb pb mb using fun k => H.small i (-x k i)
    let u := fun k => Function.update (x k) i (x k i - a k)
    let v := fun k => Function.update (x k) i (x k i + b k)
    have hu (k) : packet P (u k) = Function.update (packet P (x k)) i 0 := by
      funext j
      by_cases h : j = i
      · subst j; simp [packet,u,pa]
      simp [packet,u,h]
    have hv (k) : packet P (v k) = Function.update (packet P (x k)) i 0 := by
      funext j
      by_cases h : j = i
      · subst j; simp [packet,v,pb]
      simp [packet,v,h]
    have hzero : Tendsto (fun k => H.K * ‖P (x k i)‖) atTop (𝓝 0) := by
      simpa [hy,packet] using ((tendsto_pi_nhds.mp hx i).norm.const_mul H.K)
    have ha0 := squeeze_zero_norm (f := fun k => H.inc i (a k)) ma hzero
    have hb0 := squeeze_zero_norm (f := fun k => H.inc i (b k))
      (fun k => by simpa using mb k) hzero
    let w : I → ℝ := fun _ => H.K * ‖y‖ + 1
    let l := fun k => w - H.inc i (a k)
    let r := fun k => w + H.inc i (b k)
    have hl : Tendsto l atTop (𝓝 w) :=
      by simpa [l] using (tendsto_const_nhds (x := w)).sub ha0
    have hr : Tendsto r atTop (𝓝 w) :=
      by simpa [r] using (tendsto_const_nhds (x := w)).add hb0
    have hz : Tendsto (fun k => Function.update (packet P (x k)) i (0 : V)) atTop (𝓝 y) := by
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases h : j = i
      · subst j; simp [hy]
      simpa [h] using (tendsto_pi_nhds.mp hx j)
    have eventuallyWide (W : ℕ → I → ℝ) (z : ℕ → I → S)
        (hW : Tendsto W atTop (𝓝 w))
        (hZ : Tendsto (fun k => packet P (z k)) atTop (𝓝 y)) :
        ∀ᶠ k in atTop, H.chi (W k) (z k) = H.sections (W k) (z k) := by
      have each (j : I) : ∀ᶠ k in atTop, H.K * ‖packet P (z k)‖ < W k j :=
        (hZ.norm.const_mul H.K).eventually_lt (tendsto_pi_nhds.mp hW j)
          (by unfold w; linarith)
      exact (eventually_all.mpr each).mono fun k => H.wide _ _
    refine ⟨w,l,r,u,v,hl,hr,hu,hv,?_⟩
    filter_upwards [eventuallyWide l u hl (by simp_rw [hu]; exact hz),
      eventuallyWide r v hr (by simp_rw [hv]; exact hz),
      eventuallyWide (fun _ => w) x tendsto_const_nhds hx] with k left right center
    rw [left,right,center]
    refine ⟨?_,H.mono _ _ i (b k) (hb k)⟩
    simpa [l,u] using H.mono (l k) (u k) i (a k) (ha k)
end Arithmetic
end ATG.Cycle
