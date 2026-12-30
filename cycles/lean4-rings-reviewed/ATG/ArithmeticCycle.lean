import ATG.Wide
import ATG.CycleFormula

/-! Specialization to additive endpoint masses. The unknown correction
is defined from χ at zero adjusted width. In these coordinates the
separated cost involves exactly the two products of endpoint masses. -/
set_option autoImplicit false
noncomputable section
open Finset Filter Topology Matrix
namespace ATG.Cycle
variable {S V Ω : Type} [AddCommGroup S] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def energy (D : Spectral.Family V Ω) (x : V) := (∑' z, Spectral.hs (D.A z x)^2) / 2

theorem energyContinuous (D : Spectral.Family V Ω) : Continuous (energy D) := by
  have ident (m) (A : Spectral.Mat m) :
      (Aᴴ * A).trace.re = Spectral.hs A ^ 2 := by
    rw [Spectral.square, sum_comm]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_comm,← Complex.normSq_eq_norm_sq]
    exact congrArg Complex.re (Complex.mul_conj _)
  have eq : energy D = fun x => D.series 0 (fun _ => x) / 2 := by
    funext x
    change _ = (∑' z, Spectral.term 0 (D.A z) (fun _ => x)) / 2
    unfold energy
    congr 1
    apply tsum_congr
    intro z
    rw [Spectral.term_apply]
    simpa [List.ofFn_succ] using (ident _ (D.A z x)).symm
  rw [eq]
  exact ((D.continuous 0).comp (continuous_pi fun _ => continuous_id)).div_const _

theorem modelContinuous (D : Spectral.Family V Ω) (scale : ℝ) :
    Continuous (fun q : (Edge n → ℝ) × (Edge n → V) =>
      scale * matchingValue n D q.1 q.2) := by
  apply continuous_const.mul
  unfold matchingValue model
  apply continuous_finset_sum
  intro M _
  unfold term
  apply continuous_finset_prod
  intro i _
  by_cases h : i ∈ M
  · simp only [h,if_true]
    exact ((energyContinuous D).comp ((continuous_apply i).comp continuous_snd)).neg
  by_cases k : (finRotate (n+3)).symm i ∈ M
  · simp only [h,k,if_false,if_true]; exact continuous_const
  simp only [h,k,if_false,Bool.false_eq_true,add_zero]
  exact (continuous_apply i).comp continuous_fst

def widths (w : Edge n → ℝ) (a b : Edge n → S →+ ℝ)
    (x : Edge n → S) : Edge n → ℝ := fun i =>
  w i + a i (x i) + b i (x ((finRotate (n+3)).symm i))

theorem matchingCorners (P : S →+ V) (D : Spectral.Family V Ω) (w : Edge n → ℝ)
    (a b : Edge n → S →+ ℝ) (x d : Edge n → S) (c : Edge n → Bool) :
    matchingValue n D (widths w a b (vertex x d c)) (packet P (vertex x d c)) =
    model (finRotate (n+3)).symm (widths w a b x) (fun i => a i (d i))
      (fun i => b i (d ((finRotate (n+3)).symm i)))
      (fun i u => energy D (P (if u then x i + d i else x i))) c := by
  unfold matchingValue model term
  apply sum_congr rfl
  intro M _
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ M
  · simp [h,energy,packet,vertex]
  by_cases k : (finRotate (n+3)).symm i ∈ M
  · simp only [h,k,if_false,if_true]
  cases hi : c i <;> cases hj : c ((finRotate (n+3)).symm i) <;>
    simp [widths,vertex,hi,hj,h,k, -finRotate_succ_symm_apply] <;> ring


omit [NormedSpace ℝ V] in
/-- Positive interpolation followed by a cutoff. The small norm used
here is the allowance-controlling norm, not just a matrix norm. -/
theorem approximate {I : Type} (P : S →+ V) (good compact : I → S → Prop)
    (interpolate : ∀ i x, ∃ y, good i y ∧ P y = P x)
    (truncate : ∀ i y, good i y → ∃ f : ℕ → S, (∀ k, compact i (f k)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, ‖P (y - f k)‖ ≤ e k)
    (i : I) (x : S) : ∃ f : ℕ → S, (∀ k, compact i (f k)) ∧
        Tendsto (fun k => P (f k)) atTop (𝓝 (P x)) := by
  obtain ⟨y,hy,py⟩ := interpolate i x
  obtain ⟨f,hf,e,he,tail⟩ := truncate i y hy
  have h := squeeze_zero_norm (f := fun k => P (y - f k)) tail he
  refine ⟨f,hf,?_⟩
  simpa [map_sub,py] using (tendsto_const_nhds (x := P x)).sub h

def massTerm (a b : Edge n → S →+ ℝ) (d : Edge n → S) : ℝ :=
  (∏ i, a i (d i)) + ∏ i, b i (d ((finRotate (n+3)).symm i))

/-- Full algebraic/analytic deduction with no unknown correction in the
hypotheses. Fine is the outstanding construction of actual arithmetic
cut diagrams, separated contact bounds, and the polarized integral. -/
theorem fromCuts {P : S →+ V} (H : Arithmetic (Edge n) P) (D : Spectral.Family V Ω)
    (scale : ℝ) (normal : ∀ w v, H.model w v = scale * matchingValue n D w v)
    (good compact : Edge n → S → Prop)
    (interpolate : ∀ i x, ∃ y, good i y ∧ P y = P x)
    (truncate : ∀ i y, good i y → ∃ f : ℕ → S, (∀ k, compact i (f k)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, ‖P (y - f k)‖ ≤ e k)
    (base : Edge n → ℝ) (a b : Edge n → S →+ ℝ)
    (fine : ∀ x d : Edge n → S, (∀ i, compact i (d i)) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∃ w, w ≤ B ∧
        Division (finRotate (n+3)).symm (fun u => H.chi (widths base a b u) u) δ x d
          (scale * (massTerm a b d - D.series (n+1) (packet P d))) w)
    (w : Edge n → ℝ) (x : Edge n → S) :
    H.chi w x = scale * (matchingValue n D w (packet P x) -
      ∑' z, (List.ofFn (fun i : Edge n =>
        if i = 0 then Matrix.conjTranspose (D.A z (P (x i.rev)))
        else D.A z (P (x i.rev)))).prod.trace.re) := by
  classical
  refine cycle_formula H.data D scale normal compact
    (approximate P good compact interpolate truncate) (widths base a b) ?_ w x
  intro y d hd
  have h := fine y d hd
  let B := Classical.choose h
  have hb := Classical.choose_spec h
  refine {
    w := widths base a b y
    a := fun i => a i (d i)
    b := fun i => b i (d ((finRotate (n+3)).symm i))
    E := fun i u => energy D (P (if u then y i + d i else y i))
    scale := scale
    corners := fun c => (normal _ _).trans (congrArg (scale * ·) (matchingCorners P D base a b y d c))
    cost := scale * (massTerm a b d - D.series (n+1) (packet P d))
    explicitFormula := mul_sub _ _ _
    budget := B
    budget_nn := hb.1
    refineCuts := hb.2 }

end ATG.Cycle
