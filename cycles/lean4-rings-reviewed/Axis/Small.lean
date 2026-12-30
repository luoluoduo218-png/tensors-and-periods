import Axis.Three
import Pad.SectionThree

/-! The order and constants in (5) are uniform over every null
background, not chosen after the exterior thicknesses are known.
The proof does not use a closed cycle or a guard rule. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω} (b : Outside n G)

open Quantitative

theorem uniform_small {a T : ℝ} (I : Book2283 D) (N : Count D)
    (ha : 0 < a) (ha' : a < 1/2) (hT : 0 ≤ T)
    (h : ∑ v, L.archWeight v = 1) (w : WideRule S D) (s : Sources S D) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (m : ℝ) (X : Div n L m) (c : Outside n G), RimOnly D X c →
    ∀ f : Edge n → Quantitative.Test G, (∀ i, Decay a (f i)) →
    (∀ i, Quantitative.packet D (f i) = D.fourier (X.rim i)) →
    (∀ i, paperSize a j (f i) ≤ T) →
    ∀ i ε, 0 ≤ ε → ε ≤ 1 → paperSize a j (f i) ≤ ε →
      |atAll S X c - normalization S * matching D X c univ| ≤ K * ε := by
  obtain ⟨j,hj,C,hC,t⟩ := joint_bound ((book_iff _).mp I) (N.control 1 le_rfl) ha ha'
  let r := C * (T+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have g := variation_nn n hr
  refine ⟨j,hj,|normalization S| * variation n r * C + 1,by positivity,?_⟩
  intro m X c u f hf he hm i ε hε hsmall hi
  obtain ⟨hc,hb⟩ := (rim_iff _ _ _).mp u
  have p (l) : Paid D (X.rim l) r ∧ packetNorm D (X.rim l) ≤ r :=
    controlled_by (t _ _ (hf l) (he l))
      (mul_le_mul_of_nonneg_left ((hm l).trans (le_add_of_nonneg_right zero_le_one)) hC.le)
  obtain ⟨q,v⟩ := controlled_by (t _ _ (hf i) (he i)) (mul_le_mul_of_nonneg_left hi hC.le)
  have coreE := core_data c h w s X.chord hb hc
  have up := core_inertia c X.chord h w hb hc
  rw [widths c h w s X u,value_identity c X u]
  refine (squeeze_bound coreE up h (fun l => (p l).1) (fun l => (p l).2)
    (mul_nonneg hC.le hε) (mul_le_mul_of_nonneg_left (by linarith) hC.le) q v _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε


end AllPairs
end RimEuler
