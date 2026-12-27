import ATG.Periods
import Mathlib.Tactic.LinearCombination

/-! Numerical and category steps of the dimension obstruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter Set
namespace ATG.Periods

def J (k : ℕ) := (k+4).choose 4
theorem jetCount (k : ℕ) : 24 * J k = (k+1)*(k+2)*(k+3)*(k+4) := by
  unfold J
  rw [show 24 = Nat.factorial 4 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
  ring

def targetDim (k : ℕ) := 10 * J k + 4 * J (k+1) + 1 - J (k+2)
def inputDim (m r s k : ℕ) := m*(m+1)*J (k+r) + s

theorem jetGap {m : ℕ} (h : m ≤ 3) (r s : ℕ) :
    ∀ᶠ k : ℕ in atTop, inputDim m r s k < targetDim k := by
  filter_upwards [eventually_ge_atTop (100*(r+s+1))] with k hk
  have b : m * (m+1) ≤ 12 := (Nat.mul_le_mul h (Nat.succ_le_succ h))
  apply lt_of_le_of_lt (show inputDim m r s k ≤ 12 * J (k+r) + s from
    Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)
  have p : (24:ℕ) * (12*J (k+r) + s + J (k+2)) <
      24 * (10*J k + 4*J (k+1) + 1) := by
    simp only [mul_add, ← mul_assoc, mul_comm 24 12, mul_comm 24 10, mul_comm 24 4]
    rw [mul_assoc 12, mul_assoc 10, mul_assoc 4, jetCount,jetCount,jetCount,jetCount]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    zify
    rw [← sub_pos]
    ring_nf
    positivity
  unfold targetDim
  have q := Nat.lt_of_mul_lt_mul_left p
  omega

/-- Countably many different finite-dimensional jet evaluations are
allowed. The index can include both formula and compact exhaustion step. -/
theorem omitted {X ι : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [Countable ι] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (ev : ∀ i, X → Y i) (c : ∀ i, Continuous (ev i)) (o : ∀ i, IsOpenMap (ev i))
    (K : ∀ i, Set (Y i)) (closed : ∀ i, IsClosed (K i))
    (small : ∀ i, interior (K i) = ∅) :
    ∃ x : X, ∀ i, ev i x ∉ K i := by
  let U := fun i => (ev i) ⁻¹' (K i)ᶜ
  have ho (i) : IsOpen (U i) := (closed i).isOpen_compl.preimage (c i)
  have hd (i) : Dense (U i) := by
    apply dense_iff_inter_open.mpr
    intro V hv hn
    by_contra h
    have sub : ev i '' V ⊆ K i := by
      rintro _ ⟨x,hx,rfl⟩
      by_contra bad
      exact h ⟨x,hx,bad⟩
    have hi := interior_maximal sub (o i V hv)
    rw [small] at hi
    exact (hn.image (ev i)).ne_empty (subset_empty_iff.mp hi)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨x,mem_iInter.mp hx⟩

theorem minimal {X ι : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [Countable ι] {Y : ι → ℕ → Type} [∀ i k, TopologicalSpace (Y i k)]
    (m : ℕ) (r s : ι → ℕ)
    (ev : ∀ i k, X → Y i k) (c : ∀ i k, Continuous (ev i k)) (o : ∀ i k, IsOpenMap (ev i k))
    (K : ∀ i k, Set (Y i k)) (closed : ∀ i k, IsClosed (K i k))
    (small : ∀ i k, inputDim m (r i) (s i) k < targetDim k → interior (K i k) = ∅)
    (covers : ∀ x, ∃ i, ∀ k, ev i k x ∈ K i k) : 4 ≤ m := by
  by_contra! h
  choose k hk using fun i => (jetGap (m := m) (by omega) (r i) (s i)).exists
  obtain ⟨x,hx⟩ := omitted (fun i => ev i (k i)) (fun i => c i _) (fun i => o i _)
    (fun i => K i (k i)) (fun i => closed i _) (fun i => small i _ (hk i))
  obtain ⟨i,hi⟩ := covers x
  exact hx i (hi _)
end ATG.Periods
