import Pad.Fit
import Pad.Book

/-! Nonvacuity check. At a nonzero frequency the full uniform hypothesis
has an explicit witness, with zero loss. The old interface is exercised
on an input with nonzero packet. Neither example is an Artin spectrum. -/
set_option autoImplicit false
noncomputable section
open Real Set ATG.Cycle.Fine.Analytic
namespace Quantitative.Example
open Obstruction

def formula (a b c : ℝ) (j : ℕ) := 4 * cost b c j * price a

theorem example_estimate {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Interpolate (SamePacket (node freq)) a b c 0 (formula a b c) := by
  intro T E he f hf
  obtain ⟨u,e,hu⟩ := he.intervals 16 (by norm_num)
  rw [show (16:ℝ)/2 = 8 by norm_num] at e
  have w := build_fit hf hb e hu
  refine ⟨_,⟨w.decay,w.nn,(support_iff he.closed).mpr w.off,?_⟩,built (u-6) f⟩
  intro j
  rw [← (w.decay.shifted T).size_eq,add_zero,← hf.size_eq]
  apply (w.bound j).trans
  have hm : 0 ≤ formula a b c j := by
    have hp := factor_pos (b:=a) (u:=0) (by simpa using ha)
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (exp_pos _).le ((base_decay hb).nonneg j)))
      (div_nonneg hp.le (norm_nonneg _))
  rw [mul_assoc (formula a b c j)]
  exact mul_le_mul_of_nonneg_left ((hf.mono (Nat.zero_le j)).trans
    (le_mul_of_one_le_left (hf.nonneg j)
      (one_le_exp_iff.mpr (mul_nonneg ha.le (abs_nonneg _))))) hm

theorem example_volume : VolumeI (node freq) := by
  intro a b c ha _ hb _
  exact ⟨0,formula a b c,example_estimate ha (by linarith)⟩

theorem example_book : Book2283 (node freq) := (book_iff _).mpr example_volume

theorem example_fixed : Fixed (node freq) 0 (formula (1/4) 1 (3/2)) :=
  example_estimate (by norm_num) (by norm_num)

def example_padding (B : Control (node freq)) : Padding B :=
  example_fixed.padding B (Nat.zero_le _)

def nonzero_input := seamOf base (base_decay (show (0:ℝ) < 1 from zero_lt_one)) (by norm_num)

theorem nonempty_packet : (node freq).fourier nonzero_input ≠ 0 := by
  rw [nonzero_input,packet_seam]
  intro e
  have h := coeff_eq base
  rw [e] at h
  exact coeff_nonzero h.symm

theorem succeeds (n : ℕ) (d : Bool) :
    let B := (count freq).control (n+1) (by omega)
    ∃ y r, Jet B.k nonzero_input r ∧ Facing d y ∧
      (node freq).fourier y = (node freq).fourier nonzero_input ∧
      (node freq).fourier y ≠ 0 ∧ cheap y ((example_padding B).C * r) := by
  intro B
  obtain ⟨r,h⟩ := bounds nonzero_input B.k
  obtain ⟨y,hy,e,m⟩ := (example_padding B).lift d _ _ h
  exact ⟨y,r,h,hy,e,e.symm ▸ nonempty_packet,m⟩

end Quantitative.Example
