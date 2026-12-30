import Pad.Pieces
import Pad.Transfer

/-! The single rank and constant used in §3 of the cycle manuscript.
The input representative is arbitrary. No orbital or cycle identity,
no Euler bound and no small-correction assertion is used. -/
set_option autoImplicit false
noncomputable section
open Real ATG ATG.Cycle.Fine.Analytic
namespace Quantitative
variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
  {a : ℝ} {k : ℕ} {C : ℕ → ℝ} {x : Signed G} {f : Test G}

def packetNorm (D : Spectrum G Ω) (x : Signed G) :=
  √(∑' z, Spectral.hs (D.fourier x z)^2)

theorem spectrum_bound (B : Control D) (x : Signed G) :
    Summable (fun z => Spectral.hs (D.fourier x z)^2) ∧ packetNorm D x ≤ B.C * ‖B.P x‖ := by
  have h : Summable (fun z => Spectral.hs (D.fourier x z)^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (B.square (B.P x))
  exact ⟨h,sqrt_le_iff.mpr ⟨mul_nonneg B.nn (norm_nonneg _),
    h.tsum_le_of_sum_le (B.square (B.P x))⟩⟩

def combinedRank (B : Control D) (k : ℕ) := max 2 (B.k + k)
def combinedCost (B : Control D) (C : ℕ → ℝ) :=
  1 + 4 * liftCost C + |C B.k| + B.C * |C B.k|

theorem cost_comparisons (B : Control D) (C : ℕ → ℝ) :
    0 < combinedCost B C ∧ 4 * liftCost C ≤ combinedCost B C ∧
    |C B.k| ≤ combinedCost B C ∧ B.C * |C B.k| ≤ combinedCost B C := by
  have h := mul_nonneg B.nn (abs_nonneg (C B.k))
  unfold combinedCost
  constructor
  · linarith [cost_nn C,abs_nonneg (C B.k)]
  exact ⟨by linarith [abs_nonneg (C B.k)],by linarith [cost_nn C],
    by linarith [cost_nn C,abs_nonneg (C B.k)]⟩

def Controlled (B : Control D) (x : Signed G) (r : ℝ) :=
  (∃ y, Allowance D x y ∧ cheap y r) ∧ ‖B.P x‖ ≤ r ∧
    Summable (fun z => Spectral.hs (D.fourier x z)^2) ∧ packetNorm D x ≤ r

theorem Interpolate.joint (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (B : Control D) (hf : Decay a f) (e : packet D f = D.fourier x) :
    Controlled B x (combinedCost B C * paperSize a (combinedRank B k) f) := by
  obtain ⟨_,c₁,c₂,c₃⟩ := cost_comparisons B C
  have u : B.k+k ≤ combinedRank B k := le_max_right _ _
  have v := (Nat.le_add_left k B.k).trans u
  have hs := hf.paper_nonneg (combinedRank B k)
  have m := (I.quotient B hf e).trans
    (mul_le_mul_of_nonneg_left (hf.paper_mono u) (abs_nonneg _))
  obtain ⟨l,r,_,_,_,_,_,al,fee⟩ := I.four hf e
  have g := mul_le_mul_of_nonneg_left (hf.paper_mono v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_nn C))
  obtain ⟨summ,sp⟩ := spectrum_bound B x
  refine ⟨⟨_,al,cheap_mono fee (g.trans (mul_le_mul_of_nonneg_right c₁ hs))⟩,
    m.trans (mul_le_mul_of_nonneg_right c₂ hs),summ,sp.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left m B.nn).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c₃ hs)

theorem joint_bound (H : VolumeI D) (B : Control D) (ha : 0 < a) (ha' : a < 1/2) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (x : Signed G) (f : Test G), Decay a f → packet D f = D.fourier x →
        Controlled B x (c * paperSize a j f) := by
  obtain ⟨k,C,I⟩ := H a 1 (3/2) ha ha' (by norm_num) (by norm_num)
  exact ⟨combinedRank B k,le_max_left _ _,combinedCost B C,(cost_comparisons B C).1,
    fun _ _ hf e => I.joint B hf e⟩

end Quantitative
