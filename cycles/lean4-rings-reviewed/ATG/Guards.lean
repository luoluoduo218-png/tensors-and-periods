import ATG.Matching
import ATG.Contact

/-! From successively guarded cuts to the comparison on a separated box.
A subdivision certificate is a finite tree of one-coordinate splits. A
leaf includes the two Euler computations and a bound on the pole mass.
No comparison for the closed box is a field of the certificate. -/
set_option autoImplicit false
noncomputable section
open Finset Filter Topology
namespace ATG.Cycle
variable {I S V : Type} [Fintype I] [DecidableEq I] [AddCommGroup S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem box_split (F : (I → S) → ℝ) (x d : I → S) (i : I) (a : S) :
    box F x d = box F x (Function.update d i a) +
      box F (Function.update x i (x i + a)) (Function.update d i (d i - a)) := by
  let d₁ := Function.update d i a
  let d₂ := Function.update d i (d i - a)
  let y := Function.update x i (x i + a)
  let R := fun b => F (vertex x d b) - F (vertex x d₁ b) - F (vertex y d₂ b)
  have err (b : I → Bool) : R b = -F (Function.update (vertex x d b) i (x i + a)) := by
    have mid (u v : I → S) (hx : ∀ j, j ≠ i → u j = x j)
        (hd : ∀ j, j ≠ i → v j = d j) (hi : vertex u v b i = x i + a) :
        vertex u v b = Function.update (vertex x d b) i (x i + a) := by
      funext j
      by_cases h : j = i
      · subst j; simpa using hi
      simp [vertex, h, hx j h, hd j h]
    unfold R
    cases hb : b i
    · have t : vertex x d₁ b = vertex x d b := by
        funext j
        by_cases h : j = i <;> simp [vertex,d₁,h,hb]
      rw [t, mid y d₂ (by intro j h; simp [y,h])
        (by intro j h; simp [d₂,h]) (by simp [vertex,hb,y]), sub_self,zero_sub]
    · have t : vertex y d₂ b = vertex x d b := by
        funext j
        by_cases h : j = i
        · simp [vertex,h,hb,y,d₂,add_assoc,sub_eq_add_neg,add_comm,add_left_comm]
        simp [vertex,h,y,d₂]
      rw [t, mid x d₁ (by simp) (by intro j h; simp [d₁,h]) (by simp [vertex,hb,d₁])]
      ring
  have z : mixed R = 0 := by
    apply absent _ i
    intro b
    rw [err,err]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j; simp
    simp [hj, vertex, toggle]
  simp only [mixed, R, mul_sub, sum_sub_distrib] at z
  change box F x d = box F x d₁ + box F y d₂
  unfold box
  linarith

/-- A length is monotone on the lattice of subobjects. The closed cut
may have H⁻¹ of any nonnegative length. -/
structure CutTest (p : Equiv.Perm I) (closed cost weight tol : ℝ) where
  L : Type
  [supL : SemilatticeSup L]
  len : L → ℝ
  mono : Monotone len
  total : ℝ
  n : ℕ
  edge : ℕ → L
  guard : ℕ → L
  path : L
  incl : ∀ i ≤ n, edge i ≤ path
  first : guard 0 ≤ edge 0
  step : ∀ i < n, guard (i+1) ≤ guard i ⊔ edge (i+1)
  closing : L
  pole : L
  last : pole ≤ guard n ⊔ closing
  loss : ℝ
  nonneg : 0 ≤ loss
  cone : closed = total - len (path ⊔ closing) - loss
  scale : ℝ
  w : I → ℝ
  a : I → ℝ
  d : I → ℝ
  energy : I → Bool → ℝ
  j : I
  zero : d j = 0
  marked : total - len (path ⊔ pole) = scale * mixed (model p w a d energy)
  contact : Contact scale (∏ i, a i) cost weight tol

variable [Nonempty I] {p : Equiv.Perm I}

theorem CutTest.compare (hp : SingleCycle p) {closed cost weight tol : ℝ}
    (t : CutTest p closed cost weight tol) : closed ≤ cost + tol * weight := by
  letI := t.supL
  have inc (i : ℕ) (h : i ≤ t.n) : t.guard i ≤ t.path := by
    induction i with
    | zero => exact t.first.trans (t.incl 0 h)
    | succ i ih => exact (t.step i h).trans (sup_le (ih (Nat.le_of_succ_le h)) (t.incl _ h))
  have le : t.path ⊔ t.pole ≤ t.path ⊔ t.closing :=
    sup_le le_sup_left (t.last.trans (sup_le_sup_right (inc _ le_rfl) _))
  have h := t.marked
  rw [pinned p hp _ _ _ _ t.j t.zero] at h
  linarith only [h,t.contact.bound,t.cone,t.nonneg,t.mono le]

/-- The sums of the contact integrals and their *weighted* errors are
carried separately. The closing edge need never be subdivided. -/
inductive Division (p : Equiv.Perm I) (F : (I → S) → ℝ) (tol : ℝ) :
    (I → S) → (I → S) → ℝ → ℝ → Prop
  | leaf {x d cost w} (t : CutTest p (box F x d) cost w tol) : Division p F tol x d cost w
  | join {x d c₁ c₂ e₁ e₂} (i : I) (a : S)
      (l : Division p F tol x (Function.update d i a) c₁ e₁)
      (r : Division p F tol (Function.update x i (x i+a)) (Function.update d i (d i-a)) c₂ e₂) :
      Division p F tol x d (c₁+c₂) (e₁+e₂)

theorem Division.bound (hp : SingleCycle p) {F : (I → S) → ℝ} {x d : I → S} {cost w tol : ℝ}
    (t : Division p F tol x d cost w) : box F x d ≤ cost + tol*w := by
  induction t with
  | leaf h => exact h.compare hp
  | join i a _ _ hl hr =>
    rw [box_split _ _ _ i a, mul_add]
    linarith


/-- Data on a separated box with fixed initial axis poles. The cost
identity is the polarized explicit formula for the contact integral.
The refinements require the same total cost for every tolerance. -/
structure Separated (p : Equiv.Perm I) (F M : (I → S) → ℝ)
    (x d : I → S) (trace : ℝ) where
  w : I → ℝ
  a : I → ℝ
  b : I → ℝ
  E : I → Bool → ℝ
  scale : ℝ
  corners : ∀ c, M (vertex x d c) = scale * model p w a b E c
  cost : ℝ
  explicitFormula : cost = scale * ((∏ i, a i) + ∏ i, b i) - trace
  budget : ℝ
  budget_nn : 0 ≤ budget
  refineCuts : ∀ tol : ℝ, 0 < tol → ∃ w, w ≤ budget ∧ Division p F tol x d cost w

theorem Separated.upper (hp : SingleCycle p) {F M C : (I → S) → ℝ}
    (relation : ∀ x, F x = M x + C x) {x d : I → S} {trace : ℝ}
    (t : Separated p F M x d trace) : box C x d ≤ -trace := by
  have eq : box F x d = t.scale * mixed (model p t.w t.a t.b t.E) + box C x d := by
    simp only [box, mixed, relation, t.corners, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intros
    ring
  rw [allocations p hp] at eq
  by_contra! h
  let ε := (box C x d + trace) / (t.budget + 1)
  have b : 0 < t.budget + 1 := by linarith [t.budget_nn]
  have pos : 0 < ε := div_pos (by linarith) b
  have e : ε * (t.budget + 1) = box C x d + trace := div_mul_cancel₀ _ b.ne'
  obtain ⟨w,hw,cert⟩ := t.refineCuts ε pos
  linarith only [eq,cert.bound hp,t.explicitFormula,e,pos,mul_le_mul_of_nonneg_left hw pos.le]

/-- Conditional simple-cycle theorem. T already includes normalization λ.
An actual arithmetic instantiation must supply cut tests and interpolation. -/
theorem euler (hp : SingleCycle p) {P : S →+ V} {C : (I → S) → ℝ}
    (W : WidthData P C) (T : MultilinearMap ℝ (fun _ : I => V) ℝ)
    (ht : Continuous T) (adm : I → S → Prop)
    (pad : ∀ i (s : S), ∃ d : ℕ → S, (∀ k, adm i (d k)) ∧
      Tendsto (fun k => P (d k)) atTop (𝓝 (P s)))
    (width : (I → S) → I → ℝ)
    (localTests : ∀ x d : I → S, (∀ i, adm i (d i)) →
      Separated p (fun u => W.chi (width u) u)
        (fun u => W.model (width u) (packet P u)) x d (T (packet P d)))
    (w : I → ℝ) (x : I → S) : W.chi w x = W.model w (packet P x) - T (packet P x) := by
  have hb (y d : I → S) (h : ∀ i, adm i (d i)) : box C y d ≤ -T (packet P d) :=
    (localTests y d h).upper hp (fun u => W.shift (width u) u)
  rw [W.shift, unique W T ht adm pad hb, sub_eq_add_neg]

end ATG.Cycle
