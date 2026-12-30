import Pad.Moment

/-! Both signs of the translated estimate, independently of any
positivity or disjointness argument. -/
set_option autoImplicit false
noncomputable section
open Real Set ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G : Type} [Group G] [Fintype G] {a b s T : ℝ} {E : Set ℝ} {k : ℕ}
  {C : ℕ → ℝ} {f P : Test G}

def scale (a b : ℝ) (k : ℕ) (C : ℕ → ℝ) (f : Test G) :=
  factor b (1/2) * |C 0| * paperSize a k f

abbrev Output.toSeam (h : Output a b T E k C f P) (hb : 1/2 < b) : Signed G :=
  seamOf P h.smoothDecay hb

theorem Output.all_moments (h : Output a b T E k C f P) (hf : Decay a f)
    (hb : 1/2 < b) (hs : s ∈ Icc (0:ℝ) 1) :
    |average G s hs (h.toSeam hb)| ≤
      factor b (s-1/2) * |C 0| * paperSize a k f * exp (a * |T| + (s-1/2)*T) := by
  refine (whole_bound h.smoothDecay hb hs T).trans ?_
  have pos := factor_pos (inside hb hs)
  refine (mul_le_mul_of_nonneg_left (h.bound hf)
    (mul_pos pos (exp_pos _)).le).trans_eq ?_
  rw [exp_add]
  ring

theorem Output.masses (h : Output a b T E k C f P) (hf : Decay a f) (hb : 1/2 < b) :
    |(seam G).μ (h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| - T/2) ∧
    |(seam G).ν (h.toSeam hb)| ≤ scale a b k C f * exp (a * |T| + T/2) := by
  constructor
  · have e := h.all_moments hf hb (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    rw [zero_sub,factor_even,show a * |T| + -(1/2)*T = a * |T| - T/2 by ring] at e
    exact e
  · have e := h.all_moments hf hb (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show (1/2)*T = T/2 by ring] at e
    exact e

theorem Output.combined (h : Output a b T E k C f P) (hf : Decay a f) (hb : 1/2 < b) :
    exp (T/2) * |(seam G).μ (h.toSeam hb)| + exp (-(T/2)) * |(seam G).ν (h.toSeam hb)| ≤
      2 * scale a b k C f * exp (a * |T|) := by
  obtain ⟨u,v⟩ := h.masses hf hb
  refine (add_le_add (mul_le_mul_of_nonneg_left u (exp_pos _).le)
    (mul_le_mul_of_nonneg_left v (exp_pos _).le)).trans_eq ?_
  rw [exp_sub,exp_add,exp_neg]
  field_simp
  ring

omit [Fintype G] in
theorem Output.zero (h : Output a b T E k C f P) (hf : Decay a f)
    (e : paperSize a k f = 0) : P = 0 := by
  have p := h.bound hf
  rw [e,mul_zero] at p
  have z := ((h.smoothDecay.shifted T).zero_iff 0).mp
    (le_antisymm p ((h.smoothDecay.shifted T).nonneg 0))
  funext g t
  simpa only [shift,Pi.zero_apply,add_sub_cancel] using congrFun (congrFun z g) (t-T)

end Quantitative
