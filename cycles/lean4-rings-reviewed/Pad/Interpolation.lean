import Pad.Uniform

/-! External interpolation statements. No seam, quotient, endpoint mass,
closed loop or estimate on a representative occurs in these hypotheses. -/
set_option autoImplicit false
noncomputable section
open Real ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} {a b c T : ℝ} {f P : Test G} {C : ℕ → ℝ} {E : Set ℝ} {k : ℕ}

theorem decay_shift_iff (T : ℝ) : Decay a (shift T f) ↔ Decay a f := by
  refine ⟨fun h => ?_,fun h => h.shifted T⟩
  have e : shift (-T) (shift T f) = f := by
    funext g t
    simp only [shift,add_neg_cancel_left]
  exact e ▸ h.shifted (-T)

theorem sample_neg (a : ℝ) (f : Test G) (n : ℕ) (g : G) (x : ℝ) :
    sample a (-f) n g x = sample a f n g x := by
  unfold sample
  change exp _ * |iteratedDeriv n (fun s => -f g s) x| = _
  rw [iteratedDeriv_neg,abs_neg]

theorem Decay.neg (h : Decay a f) : Decay a (-f) := by
  refine ⟨h.positive,fun g => (h.smooth g).neg,fun k => ?_⟩
  simpa only [values,sample_neg] using h.finite k

theorem paperSize_neg (a : ℝ) (j : ℕ) (f : Test G) :
    paperSize a j (-f) = paperSize a j f := by
  simp only [paperSize,rows,sample_neg]

theorem Decay.paper_nonneg [Nonempty G] (h : Decay a f) (k : ℕ) :
    0 ≤ paperSize a k f := (h.size_eq k).symm ▸ h.nonneg k

/-- The same P must satisfy all estimates. The translates are P(T+t,g). -/
structure Output (a b T : ℝ) (E : Set ℝ) (k : ℕ) (C : ℕ → ℝ) (f P : Test G) : Prop where
  smoothDecay : Decay b P
  nonnegative : ∀ g t, 0 ≤ P g t
  supported : ∀ g, tsupport (P g) ⊆ E
  estimate : ∀ j, paperSize b j (shift T P) ≤ C j * exp (a * |T|) * paperSize a (j+k) f

/-- The constants precede T,E,f, and are shared by both signs and both sides. -/
def Interpolate (R : Test G → Test G → Prop) (a b c : ℝ) (k : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ T E, Room c T E → ∀ f, Decay a f → ∃ P, Output a b T E k C f P ∧ R P f

theorem Interpolate.map {R S : Test G → Test G → Prop}
    (h : Interpolate R a b c k C) (w : ∀ P f, R P f → S P f) :
    Interpolate S a b c k C := by
  intro T E he f hf
  obtain ⟨P,p,r⟩ := h T E he f hf
  exact ⟨P,p,w P f r⟩

/-- Vol. I int:padding, only the first assertion, no prescribed lower bound. -/
def SamePacket [Group G] [Fintype G] (D : Spectrum G Ω) (P f : Test G) :=
  packet D P = packet D f

def VolumeI [Group G] [Fintype G] (D : Spectrum G Ω) : Prop :=
  ∀ a b c, 0 < a → a < 1/2 → 1/2 < b → 1 ≤ c →
    ∃ k C, Interpolate (SamePacket D) a b c k C

theorem Output.bound [Nonempty G] (h : Output a b T E k C f P) (hf : Decay a f) :
    size b 0 (shift T P) ≤ |C 0| * exp (a * |T|) * paperSize a k f := by
  rw [(h.smoothDecay.shifted T).size_eq]
  have e := h.estimate 0
  rw [zero_add] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) (hf.paper_nonneg k))

end Quantitative
