import ATG.Cycles

/-! Equations (6) and (7). The cycle is encoded by a transitive permutation
p. Edge i joins i to p⁻¹ i. Inputs a, d are the two *endpoint* increments
at vertex i. The two values of each edge's energy are unrestricted. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle
variable {I : Type} [Fintype I] [DecidableEq I]

def mixed (F : (I → Bool) → ℝ) : ℝ := ∑ b, parity b * F b

def toggle (i : I) (b : I → Bool) : I → Bool := Function.update b i (!(b i))

theorem absent (F : (I → Bool) → ℝ) (i : I)
    (h : ∀ b, F (toggle i b) = F b) : mixed F = 0 := by
  have inv : Function.Involutive (toggle i) := by
    intro b
    simp [toggle]
  have opp (b : I → Bool) : parity (toggle i b) = -parity b := by
    unfold parity
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => sign (b j))
      (mem_univ i)]
    have aux : (∏ j ∈ univ.erase i, sign (toggle i b j)) =
        ∏ j ∈ univ.erase i, sign (b j) := by
      apply prod_congr rfl
      intro j hj
      simp [toggle, (mem_erase.mp hj).1]
    rw [aux]
    cases hi : b i <;> simp [toggle,sign,hi]
  have eq : mixed F = ∑ b, -(parity b * F b) := by
    apply Fintype.sum_equiv inv.toPerm
    intro b
    change _ = -(parity (toggle i b) * F (toggle i b))
    rw [opp, h, neg_mul, neg_neg]
  rw [sum_neg_distrib] at eq
  unfold mixed at *
  linarith

theorem independent (r : Equiv.Perm I) (f : I → Bool → ℝ) :
    mixed (fun b => ∏ i, f i (b (r i))) = ∏ i, (f i true - f i false) := by
  let e : (I → Bool) ≃ (I → Bool) :=
    ⟨fun b => b ∘ r, fun b => b ∘ r.symm,
      fun b => by ext; simp, fun b => by ext; simp⟩
  have aux (i : I) : f i true - f i false = ∑ u : Bool, sign u * f i u := by
    simp [Fintype.sum_bool, sign, sub_eq_add_neg]
  simp_rw [aux]
  rw [Fintype.prod_sum (fun i u => sign u * f i u)]
  apply Fintype.sum_equiv e
  intro b
  rw [prod_mul_distrib]
  exact congrArg (fun a => a * ∏ i, f i (b (r i))) (Equiv.prod_comp r (fun i => sign (b i))).symm

def SingleCycle (p : Equiv.Perm I) := ∀ i j, ∃ k : ℕ, (p^[k]) i = j

theorem twoChoices [Nonempty I] (p : Equiv.Perm I) (hp : SingleCycle p)
    (f g : I → Bool → ℝ) :
    mixed (fun b => ∏ i, (f i (b i) + g i (b (p i)))) =
      (∏ i, (f i true - f i false)) + ∏ i, (g i true - g i false) := by
  classical
  let a : (I → Bool) → I → Bool → ℝ :=
    fun b i u => if u then g i (b (p i)) else f i (b i)
  let piece (s b : I → Bool) : ℝ := ∏ i, a b i (s i)
  have expand (b : I → Bool) :
      (∏ i, (f i (b i) + g i (b (p i)))) = ∑ s, piece s b := by
    simpa [a,piece,Fintype.sum_bool,add_comm] using Fintype.prod_sum (a b)
  let lo : I → Bool := fun _ => false
  let hi : I → Bool := fun _ => true
  have vanishPiece (s : I → Bool) (hl : s ≠ lo) (hh : s ≠ hi) : mixed (piece s) = 0 := by
    let pick : I → I := fun i => if s i then p i else i
    have bad : ¬Function.Injective pick := by
      intro inj
      have step (i : I) (h : s i = true) : s (p i) = true := by
        by_contra hn
        have hx : pick i = pick (p i) := by simp [pick,h,hn]
        exact hn ((congrArg s (inj hx).symm).trans h)
      have yes : ∃ i, s i = true := by
        by_contra! h
        exact hl (funext fun i => by simpa [lo] using h i)
      obtain ⟨i,h⟩ := yes
      apply hh
      funext j
      obtain ⟨k,rfl⟩ := hp i j
      change s (p^[k] i) = true
      induction k with
      | zero => exact h
      | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
    have miss : ∃ j, ∀ i, pick i ≠ j := by
      simpa [Function.Surjective] using mt (Finite.injective_iff_surjective.mpr) bad
    obtain ⟨j,hj⟩ := miss
    apply absent _ j
    intro b
    apply prod_congr rfl
    intro i _
    have h := hj i
    cases he : s i <;> simp [pick,he] at h <;> simp [a,toggle,h]
  have ne : lo ≠ hi := fun h => Bool.false_ne_true (congrFun h (Classical.arbitrary I))
  calc
    _ = ∑ s, mixed (piece s) := by
      simp only [mixed, expand, Finset.mul_sum]
      rw [sum_comm]
    _ = ∑ s, ((if s = lo then mixed (piece lo) else 0) +
        (if s = hi then mixed (piece hi) else 0)) := by
      apply sum_congr rfl
      intro s _
      by_cases h : s = lo
      · simp [h,ne]
      by_cases k : s = hi
      · simp [k,Ne.symm ne]
      simp [h,k,vanishPiece s h k]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq',mem_univ,if_true]
      exact congrArg₂ (· + ·) (independent (Equiv.refl I) f) (independent p g)


/-- M is the set of selected outgoing edges. Each chosen edge supplies
one negative energy and its other endpoint contributes a unit factor. -/
def matchings (p : Equiv.Perm I) : Finset (Finset I) :=
  univ.filter fun M => ∀ i ∈ M, p i ∉ M

def term (p : Equiv.Perm I) (w a d : I → ℝ) (E : I → Bool → ℝ)
    (M : Finset I) (b : I → Bool) : ℝ :=
  ∏ i, if i ∈ M then -E i (b i) else if p i ∈ M then 1 else
    w i + (if b i then a i else 0) + (if b (p i) then d i else 0)

def model (p : Equiv.Perm I) (w a d : I → ℝ) (E : I → Bool → ℝ)
    (b : I → Bool) : ℝ := ∑ M ∈ matchings p, term p w a d E M b

variable [Nonempty I]

theorem term_mixed (p : Equiv.Perm I) (hp : SingleCycle p)
    (w a d : I → ℝ) (E : I → Bool → ℝ) (M : Finset I) (hM : M ∈ matchings p) :
    mixed (term p w a d E M) =
    if M = ∅ then (∏ i, a i) + ∏ i, d i else 0 := by
  let f : I → Bool → ℝ := fun i u =>
    if i ∈ M then -E i u else if p i ∈ M then 1 else w i + (if u then a i else 0)
  let g : I → Bool → ℝ := fun i u =>
    if i ∈ M then 0 else if p i ∈ M then 0 else (if u then d i else 0)
  have eq : term p w a d E M = fun b => ∏ i, (f i (b i) + g i (b (p i))) := by
    funext b
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ M <;> by_cases hj : p i ∈ M <;> simp [f,g,hi,hj]
  rw [eq, twoChoices p hp]
  split_ifs with h
  · simp [f,g,h]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    have hj : p.symm i ∉ M := fun h' =>
      (mem_filter.mp hM).2 _ h' (by simpa using hi)
    rw [prod_eq_zero (mem_univ (p.symm i)) (by simp [f,hj,hi]),
      prod_eq_zero (mem_univ i) (by simp [g,hi]), add_zero]

theorem allocations (p : Equiv.Perm I) (hp : SingleCycle p)
    (w a d : I → ℝ) (E : I → Bool → ℝ) :
    mixed (model p w a d E) = (∏ i, a i) + ∏ i, d i := by
  unfold mixed model
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have emp : ∅ ∈ matchings p := by simp [matchings]
  exact (sum_congr rfl (fun M hM => term_mixed p hp w a d E M hM)).trans (by simp [emp])

theorem pinned (p : Equiv.Perm I) (hp : SingleCycle p)
    (w a d : I → ℝ) (E : I → Bool → ℝ) (i : I) (hz : d i = 0) :
    mixed (model p w a d E) = ∏ j, a j := by
  rw [allocations p hp, prod_eq_zero (mem_univ i) hz, add_zero]

end ATG.Cycle
