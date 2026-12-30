import Conv.Polar

/-! Agreement with Vol. I on compact cuts and balanced profiles.
A single exponent above 1/2 works at all derivative orders and all labels. -/
set_option autoImplicit false
noncomputable section
open Real Finset Quantitative MeasureTheory
open ATG.Cycle.Fine.Analytic
open ATG.Cycle (Edge)
open ATG.Cycle.Fine (pathConv atEdge atPath)
namespace RingPaper

variable {G : Type} [Fintype G]

theorem full_rate [Nonempty G] (a : Signed G) :
    ∃ d : ℝ, 1/2 < d ∧ Decay d (balancedTest a) := by
  choose r hr H using fun g => (show Rapid (a g).val from (a g).property).2
  let d := univ.inf' univ_nonempty r
  have hd : 1/2 < d := (Finset.lt_inf'_iff univ_nonempty).mpr (fun g _ => hr g)
  refine ⟨d,hd,by linarith,fun g => balanced (smooth a g),(finite_iff ..).mpr ?_⟩
  intro n
  have each (g : G) : ∃ M : ℝ, ∀ x, sample d (balancedTest a) n g x ≤ M := by
    obtain ⟨m,hm,v⟩ := H g n
    have hg : d ≤ r g := Finset.inf'_le r (mem_univ _)
    refine ⟨m,fun x => sample_le.mpr ((v x).trans ?_)⟩
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (abs_nonneg x))) hm
  choose M hM using each
  obtain ⟨m,hm⟩ := Finite.bddAbove_range M
  refine ⟨m,?_⟩
  rintro _ ⟨g,x,rfl⟩
  exact (hM g x).trans (hm (Set.mem_range_self g))

variable [Group G]

theorem conv_nonneg (a b : Signed G) (ha : ∀ g t, 0 ≤ (a g).val t)
    (hb : ∀ g t, 0 ≤ (b g).val t) (g : G) (t : ℝ) : 0 ≤ (conv a b g).val t := by
  rw [conv_apply,product]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun j _ => integral_nonneg fun y =>
    mul_nonneg (ha j y) (hb _ (t-y))

theorem chain_cut (e : ℕ → Signed G) (k : ℕ) (h : ∀ j ≤ k, Cut (e j)) :
    Cut (chain e k) ∧ chain e k = pathConv (seam G) e k := by
  induction k with
  | zero => exact ⟨h 0 le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨hc,he⟩ := ih (fun j hj => h j (by omega))
    have ht := h (k+1) le_rfl
    rw [chain,conv_cut _ _ hc ht,pathConv]
    exact ⟨product_cut hc ht,by rw [he]; rfl⟩

theorem path_cut {n : ℕ} (a : Edge n → Signed G)
    (h : ∀ j : Fin (n+2), Cut (a j.castSucc)) :
    Cut (path a) ∧ path a = ATG.Cycle.Fine.convolution (seam G) a := by
  refine chain_cut _ _ ?_
  intro j hj
  let i : Fin (n+2) := ⟨j,by omega⟩
  rw [show atEdge a j = a i.castSucc from atPath a i]
  exact h i

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem balance_conv (a b : Signed G) (g : G) (t : ℝ) :
    Integrable (fun p : ℝ × G => balance (a p.2).val p.1 *
      balance (b (p.2⁻¹*g)).val (t-p.1)) (volume.prod (dg G)) ∧
    balance (conv a b g).val t =
      ∫ p : ℝ × G, balance (a p.2).val p.1 * balance (b (p.2⁻¹*g)).val (t-p.1)
        ∂volume.prod (dg G) := by
  have h (p : ℝ × G) : balance (a p.2).val p.1 * balance (b (p.2⁻¹*g)).val (t-p.1) =
      exp (t/2) * ((a p.2).val p.1 * (b (p.2⁻¹*g)).val (t-p.1)) := by
    rw [unbalance,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  obtain ⟨i,e⟩ := conv_integral a b g t
  simp_rw [h]
  exact ⟨i.const_mul _,by rw [balance,e,integral_const_mul]⟩

end RingPaper
