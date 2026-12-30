import Pad.Ray
import ATG.Allowance

/-! Existence of translated seams, and the one-sided lift used at zero.
Nothing here assumes a norm on packet space. -/
set_option autoImplicit false
noncomputable section
open Real Filter Topology ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
  {a b c T : ℝ} {k : ℕ} {C : ℕ → ℝ} {f P : Test G} {E : Set ℝ} {d : Bool}

omit [Group G] [Fintype G] in
theorem Output.effective (h : Output a b T E k C f P) (hb : 1/2 < b) :
    Effective (h.toSeam hb) :=
  fun g t => mul_nonneg (exp_pos _).le (h.nonnegative g t)

omit [Group G] [Fintype G] in
theorem Output.support (h : Output a b T E k C f P) (hb : 1/2 < b) (g : G) :
    tsupport (h.toSeam hb g).val ⊆ E := by
  rw [Output.toSeam,same_support]
  exact h.supported g

omit [Group G] [Fintype G] in
theorem Output.facing (h : Output a b 0 (ray d 0) k C f P) (hb : 1/2 < b) :
    Facing d (h.toSeam hb) := by
  refine ⟨h.effective hb,fun g x hx => ray_center d ?_⟩
  exact h.support hb g (subset_tsupport _ (ne_of_gt hx))

theorem Output.fourier (h : Output a b T E k C f P) (hb : 1/2 < b)
    (w : SamePacket D P f) : D.fourier (h.toSeam hb) = packet D f :=
  (packet_seam D h.smoothDecay hb).trans w

theorem Interpolate.trajectory (I : Interpolate (SamePacket D) a b c k C)
    (ha : a < 1/2) (hb : 1/2 < b) {sets : ℝ → Set ℝ} (hr : ∀ T, Room c T (sets T))
    (hf : Decay a f) :
    ∃ q : ℝ → Signed G,
      (∀ T, Effective (q T) ∧ (∀ g, tsupport (q T g).val ⊆ sets T) ∧
        D.fourier (q T) = packet D f ∧
        |(seam G).μ (q T)| ≤ scale a b k C f * exp (a * |T| - T/2) ∧
        |(seam G).ν (q T)| ≤ scale a b k C f * exp (a * |T| + T/2)) ∧
      Tendsto (fun T => (seam G).μ (q T)) atTop (𝓝 0) ∧
      Tendsto (fun T => (seam G).ν (q T)) atBot (𝓝 0) := by
  choose P out heq using fun T => I T _ (hr T) f hf
  exact ⟨fun T => (out T).toSeam hb,fun T =>
    ⟨(out T).effective hb,(out T).support hb,(out T).fourier hb (heq T),
      (out T).masses hf hb⟩,endpoint_limits out hf ha hb⟩

def liftCost (C : ℕ → ℝ) := worst 1 * |C 0|

theorem cost_formula (C : ℕ → ℝ) : liftCost C = 2 * exp (-(1/2)) * |C 0| := by
  rw [liftCost,worst_one]

theorem cost_nn (C : ℕ → ℝ) : 0 ≤ liftCost C :=
  mul_nonneg (worst_pos (by norm_num : (1/2:ℝ) < 1)).le (abs_nonneg _)

/-- Uniform quantitative lifting for every balanced input, including tests
that decay too slowly to themselves come from a signed seam. -/
theorem Interpolate.lift (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (d : Bool) (hf : Decay a f) :
    ∃ y, Facing d y ∧ D.fourier y = packet D f ∧ cheap y (liftCost C * paperSize a k f) := by
  obtain ⟨P,p,w⟩ := I 0 _ (room d 0) f hf
  have hb : (1/2:ℝ) < 1 := by norm_num
  exact ⟨p.toSeam hb,p.facing hb,p.fourier hb w,
    p.at_center hf hb ⟨le_rfl,zero_le_one⟩,p.at_center hf hb ⟨zero_le_one,le_rfl⟩⟩

end Quantitative
