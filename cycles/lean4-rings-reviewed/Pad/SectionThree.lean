import Pad.Small
import Pad.Book
import ATG.Counting

/-! §3, equation (5) of the cycle manuscript. This entry uses neither
the final trace formula nor any rules about guard chains. -/
set_option autoImplicit false
noncomputable section
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}
    {s a M : ℝ} {L : Level G} {R : Complexes n (seam G) L}

theorem controlled_by {B : Control D} {x : Signed G} {r t : ℝ} (p : Controlled B x r)
    (h : r ≤ t) : Paid D x t ∧ packetNorm D x ≤ t := by
  obtain ⟨⟨y,u,v⟩,_,_,f⟩ := p
  exact ⟨⟨y,u,cheap_mono v h⟩,f.trans h⟩

theorem small_edge (H : VolumeI D) (N : Count D) (ha : 0 < a) (ha' : a < 1/2)
    (e : EulerData R D s) (h : Inertia R D) (norm : ∑ v, L.archWeight v = 1) (hM : 0 ≤ M) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (m : ℝ) (X : Twist n (Signed G) (L.At m)), X.chord = 0 →
    ∀ f : Edge n → Test G, (∀ i, Decay a (f i)) →
    (∀ i, packet D (f i) = D.fourier (X.rim i)) →
    (∀ i, paperSize a j (f i) ≤ M) →
    ∀ i ε, 0 ≤ ε → ε ≤ 1 → paperSize a j (f i) ≤ ε →
      |R.euler (L.atBand m X) - s * intrinsic D (fullWidth L m X) X.rim| ≤ K * ε := by
  obtain ⟨j,hj,C,hC,t⟩ := joint_bound H (N.control 1 le_rfl) ha ha'
  let r := C * (M+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have g := variation_nn n hr
  refine ⟨j,hj,|s| * variation n r * C + 1,by positivity,?_⟩
  intro m X hx f hf he hm i ε hε hsmall hi
  have p (l) : Paid D (X.rim l) r ∧ packetNorm D (X.rim l) ≤ r :=
    controlled_by (t _ _ (hf l) (he l))
      (mul_le_mul_of_nonneg_left ((hm l).trans (le_add_of_nonneg_right zero_le_one)) hC.le)
  obtain ⟨q,u⟩ := controlled_by (t _ _ (hf i) (he i)) (mul_le_mul_of_nonneg_left hi hC.le)
  rw [e.widths m X hx]
  refine (squeeze_bound e h norm (fun l => (p l).1) (fun l => (p l).2)
    (mul_nonneg hC.le hε) (mul_le_mul_of_nonneg_left (by linarith) hC.le) q u _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε

end Quantitative
