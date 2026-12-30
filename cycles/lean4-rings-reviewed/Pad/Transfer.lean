import Pad.Switch

/-! Transfer ALL derivative estimates to a single effective seam. This
also handles the arbitrary, slowly decaying representatives of §3. -/
set_option autoImplicit false
noncomputable section
open Real ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {d : Bool}
  {a : ℝ} {k : ℕ} {C : ℕ → ℝ} {f P : Test G}

theorem Decay.paper_mono {G : Type} [Nonempty G] {f : Test G} (h : Decay a f)
    {i j : ℕ} (e : i ≤ j) : paperSize a i f ≤ paperSize a j f := by
  rw [← h.size_eq,← h.size_eq]
  exact h.mono e

omit [Group G] [Fintype G] in
theorem output_jet [Nonempty G] (h : Output a 1 0 (ray d 0) k C f P) (hf : Decay a f)
    (hb : (1/2:ℝ) < 1) (j : ℕ) :
    Jet j (seamOf P h.smoothDecay hb) (|C j| * paperSize a (j+k) f) := by
  have w := h.estimate j
  rw [shift_zero,abs_zero,mul_zero,exp_zero,mul_one,← h.smoothDecay.size_eq] at w
  have le := w.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hf.paper_nonneg _))
  refine ⟨mul_nonneg (abs_nonneg _) (hf.paper_nonneg _),?_⟩
  intro g n hn x
  change |iteratedDeriv n (balance (undo P g)) x| ≤ _
  rw [undo_balance]
  refine (h.smoothDecay.point hn g x).trans (mul_le_mul le
    (exp_le_exp.mpr ?_) (exp_pos _).le (mul_nonneg (abs_nonneg _) (hf.paper_nonneg _)))
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg x)

theorem Interpolate.full_lift (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (d : Bool) (hf : Decay a f) :
    ∃ y, Facing d y ∧ D.fourier y = packet D f ∧ cheap y (liftCost C * paperSize a k f) ∧
      ∀ j, Jet j y (|C j| * paperSize a (j+k) f) := by
  obtain ⟨P,h,m⟩ := I 0 _ (room d 0) f hf
  have hb : (1/2:ℝ) < 1 := by norm_num
  exact ⟨h.toSeam hb,h.facing hb,h.fourier hb m,
    ⟨h.at_center hf hb ⟨le_rfl,zero_le_one⟩,h.at_center hf hb ⟨zero_le_one,le_rfl⟩⟩,
    output_jet h hf hb⟩

theorem Interpolate.quotient (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (B : Control D) (hf : Decay a f) {x : Signed G} (e : packet D f = D.fourier x) :
    ‖B.P x‖ ≤ |C B.k| * paperSize a (B.k+k) f := by
  obtain ⟨y,_,m,_,h⟩ := I.full_lift true hf
  have z : B.project y = B.project x := B.inject (m.trans e)
  change ‖B.project x‖ ≤ _
  rw [← z]
  exact B.cost (h B.k)

end Quantitative
