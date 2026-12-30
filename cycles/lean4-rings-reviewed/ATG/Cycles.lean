import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-box uniqueness behind the simple-cycle formula, for an arbitrary finite
index type. The external arithmetic and local estimates are explicit inputs.
In particular the unknown correction is NOT assumed continuous on packets.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
namespace ATG.Cycle
variable {I S V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup S] [NormedAddCommGroup V] [NormedSpace ℝ V]

def sign (b : Bool) : ℝ := if b then 1 else -1
def parity (b : I → Bool) : ℝ := ∏ i, sign (b i)
def vertex (x d : I → S) (b : I → Bool) : I → S :=
  fun i => if b i then x i + d i else x i
def box (F : (I → S) → ℝ) (x d : I → S) : ℝ :=
  ∑ b : I → Bool, parity b * F (vertex x d b)

def packet (P : S →+ V) (x : I → S) := fun i => P (x i)

/-- The two comparisons at a common wide width. The two outside widths
may vary and approach w. Only the comparison objects have a missing edge. -/
structure WidthData (P : S →+ V) (C : (I → S) → ℝ) where
  model : (I → ℝ) → (I → V) → ℝ
  regular : Continuous (Function.uncurry model)
  chi : (I → ℝ) → (I → S) → ℝ
  shift : ∀ w x, chi w x = model w (packet P x) + C x
  forest : ∀ w x i, P (x i) = 0 → chi w x = model w (packet P x)
  compareWide : ∀ (x : ℕ → I → S) (y : I → V) (i : I),
    Tendsto (fun k => packet P (x k)) atTop (𝓝 y) → y i = 0 →
    ∃ (w : I → ℝ) (l r : ℕ → I → ℝ) (u v : ℕ → I → S),
      Tendsto l atTop (𝓝 w) ∧ Tendsto r atTop (𝓝 w) ∧
      (∀ k, packet P (u k) = Function.update (packet P (x k)) i 0) ∧
      (∀ k, packet P (v k) = Function.update (packet P (x k)) i 0) ∧
      ∀ᶠ k in atTop, chi (l k) (u k) ≤ chi w (x k) ∧ chi w (x k) ≤ chi (r k) (v k)

omit [Fintype I] [NormedSpace ℝ V] in
theorem vanish {P : S →+ V} {C : (I → S) → ℝ} (W : WidthData P C)
    (x : ℕ → I → S) (y : I → V) (i : I)
    (h : Tendsto (fun k => packet P (x k)) atTop (𝓝 y)) (z : y i = 0) :
    Tendsto (fun k => C (x k)) atTop (𝓝 0) := by
  obtain ⟨w,l,r,u,v,hl,hr,hu,hv,bounds⟩ := W.compareWide x y i h z
  have he : Tendsto (fun k => Function.update (packet P (x k)) i (0 : V)) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : j = i
    · subst j
      simp [z]
    · simpa [Function.update_of_ne hij] using (tendsto_pi_nhds.mp h j)
  have side (a : ℕ → I → ℝ) (f : ℕ → I → S)
      (ha : Tendsto a atTop (𝓝 w))
      (hf : ∀ k, packet P (f k) = Function.update (packet P (x k)) i 0) :
      Tendsto (fun k => W.chi (a k) (f k)) atTop (𝓝 (W.model w y)) := by
    have hh (k : ℕ) : P (f k i) = 0 := by
      change packet P (f k) i = 0
      rw [hf]; simp
    simp_rw [fun k => W.forest (a k) (f k) i (hh k), hf]
    exact (W.regular.tendsto (w,y)).comp (ha.prodMk_nhds he)
  have mid := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun k => W.chi w (x k)) (side l u hl hu) (side r v hr hv)
    (bounds.mono fun _ b => b.1) (bounds.mono fun _ b => b.2)
  have hm : Tendsto (fun k => W.model w (packet P (x k))) atTop (𝓝 (W.model w y)) :=
    (W.regular.tendsto (w,y)).comp (tendsto_const_nhds.prodMk_nhds h)
  simpa [W.shift] using mid.sub hm

/-- All 2^n corners are accounted for. No parity assumption on n. -/
theorem signed_limit {P : S →+ V} {C : (I → S) → ℝ}
    (W : WidthData P C) (T : MultilinearMap ℝ (fun _ : I => V) ℝ)
    (ht : Continuous T) (adm : I → S → Prop)
    (pad : ∀ i (s : S), ∃ d : ℕ → S, (∀ k, adm i (d k)) ∧
      Tendsto (fun k => P (d k)) atTop (𝓝 (P s)))
    (upper : ∀ x d : I → S, (∀ i, adm i (d i)) → box C x d ≤ -T (packet P d))
    (x : I → S) (b : I → Bool) :
    parity b * C x ≤ -(parity b * T (packet P x)) := by
  classical
  choose a ha hb using fun i => pad i (if b i then x i else -x i)
  let d : ℕ → I → S := fun k i => a i k
  let l : ℕ → I → S := fun k i => if b i then x i - d k i else x i
  have hd : Tendsto (fun k => packet P (d k)) atTop
      (𝓝 (fun i => sign (b i) • P (x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases h : b i <;> simpa [sign, h, packet, d] using hb i
  have each (c : I → Bool) :
      Tendsto (fun k => parity c * C (vertex (l k) (d k) c)) atTop
        (𝓝 (if c = b then parity b * C x else 0)) := by
    split_ifs with he
    · subst c
      have same (k : ℕ) : vertex (l k) (d k) b = x := by
        funext i
        cases h : b i <;> simp [vertex,l,h]
      simp_rw [same]
      exact tendsto_const_nhds
    · have diff : ∃ i, c i ≠ b i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := diff
      let y : I → V := fun j => if c j = b j then P (x j) else 0
      have hlim : Tendsto (fun k => packet P (vertex (l k) (d k) c)) atTop (𝓝 y) := by
        apply tendsto_pi_nhds.mpr
        intro j
        have ha' := hb j
        have hx : Tendsto (fun _ : ℕ => P (x j)) atTop (𝓝 (P (x j))) := tendsto_const_nhds
        cases h₁ : b j <;> cases h₂ : c j
        · simp [y,packet,vertex,l,h₁,h₂]
        · simpa [packet,y,vertex,l,d,h₁,h₂] using hx.add ha'
        · simpa [packet,y,vertex,l,d,h₁,h₂] using hx.sub ha'
        · simp [y,packet,vertex,l,h₁,h₂]
      have hz := vanish W (fun k => vertex (l k) (d k) c) y i hlim (by simp [y,hi])
      simpa using hz.const_mul (parity c)
  have left : Tendsto (fun k => box C (l k) (d k)) atTop (𝓝 (parity b * C x)) := by
    simpa [box] using (tendsto_finset_sum univ fun c _ => each c)
  have right := ((ht.tendsto _).comp hd).neg
  have h := le_of_tendsto_of_tendsto left right
    (Eventually.of_forall fun k => upper (l k) (d k) (fun i => ha i k))
  simpa [T.map_smul_univ, parity, packet, smul_eq_mul] using h


theorem unique [Nonempty I] {P : S →+ V} {C : (I → S) → ℝ}
    (W : WidthData P C) (T : MultilinearMap ℝ (fun _ : I => V) ℝ)
    (ht : Continuous T) (adm : I → S → Prop)
    (pad : ∀ i (s : S), ∃ d : ℕ → S, (∀ k, adm i (d k)) ∧
      Tendsto (fun k => P (d k)) atTop (𝓝 (P s)))
    (upper : ∀ x d : I → S, (∀ i, adm i (d i)) → box C x d ≤ -T (packet P d))
    (x : I → S) : C x = -T (packet P x) := by
  classical
  let j : I := Classical.arbitrary I
  let b : I → Bool := fun i => if i = j then false else true
  have hneg : parity b = -1 := by
    unfold parity
    rw [prod_eq_single j]
    · simp [b,sign]
    · intro i _ hi
      simp [b,hi,sign]
    · simp
  have h₁ := signed_limit W T ht adm pad upper x (fun _ => true)
  have h₂ := signed_limit W T ht adm pad upper x b
  rw [hneg] at h₂
  simp [parity, sign] at h₁
  linarith

end ATG.Cycle
