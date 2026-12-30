import Axis.CellValue
import Pad.SectionThree

/-! Manuscript (5) for mixed place and time poles. The chosen order
and constant are independent of all poles and all exterior profiles. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable [MeasurableSpace G] [MeasurableSingletonClass G]
open Quantitative

variable {W : Diagram n L} {D : Spectrum G Ω}

theorem uniform_small {a T : ℝ} (I : Book2283 D) (N : Count D)
    (ha : 0 < a) (ha' : a < 1/2) (hT : 0 ≤ T)
    (h : ∑ v, L.archWeight v = 1) (w : WideLaw W D) (rr : ForestLaw W D) (d : EffectiveLaw W D) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ K : ℝ, 0 < K ∧
    ∀ X : Divisor n L, circle X D →
    ∀ f : Edge n → Quantitative.Test G, (∀ i, Decay a (f i)) →
    (∀ i, Quantitative.packet D (f i) = D.fourier (rim X i)) →
    (∀ i, paperSize a j (f i) ≤ T) →
    ∀ i ε, 0 ≤ ε → ε ≤ 1 → paperSize a j (f i) ≤ ε →
      |chi W X - lambda W * poly X D univ| ≤ K * ε := by
  obtain ⟨j,hj,C,hC,t⟩ := joint_bound ((book_iff _).mp I) (N.control 1 le_rfl) ha ha'
  let r := C * (T+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have g := variation_nn n hr
  refine ⟨j,hj,|lambda W| * variation n r * C + 1,by positivity,?_⟩
  intro X u f hf he hm i ε hε hsmall hi
  have p (l) : Paid D (rim X l) r ∧ packetNorm D (rim X l) ≤ r :=
    controlled_by (t _ _ (hf l) (he l))
      (mul_le_mul_of_nonneg_left ((hm l).trans (le_add_of_nonneg_right zero_le_one)) hC.le)
  obtain ⟨q,v⟩ := controlled_by (t _ _ (hf i) (he i)) (mul_le_mul_of_nonneg_left hi hC.le)
  have coreE := third h rr d X u
  have up := inertia_chart h X u w
  rw [(sums W X).unique (original_width h d X u),poly_identity h X u]
  refine (squeeze_bound coreE up h (fun l => (p l).1) (fun l => (p l).2)
    (mul_nonneg hC.le hε) (mul_le_mul_of_nonneg_left (by linarith) hC.le) q v _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε

end RimEuler.Cells
