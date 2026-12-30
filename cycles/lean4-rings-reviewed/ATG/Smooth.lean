import ATG.GuardPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! One-colour localization and explicit plateau construction.
Only the ordinary function space interpretation of the cut labels is needed. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped ContDiff
namespace ATG.Cycle.Fine
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}

structure Functions (A : Seam S G) : Prop where
  ext : ∀ {s t}, (∀ x g, A.val s x g = A.val t x g) → s = t
  add : ∀ s t x g, A.val (s+t) x g = A.val s x g + A.val t x g
  smooth : ∀ s, A.cut s → ∀ g, ContDiff ℝ ∞ (fun x => A.val s x g)
  nn : ∀ s, A.cut s → ∀ x g, 0 ≤ A.val s x g
  includeFn : ∀ (f : ℝ → ℝ) (g : G) (l r : ℝ), ContDiff ℝ ∞ f →
    (∀ x, 0 ≤ f x) → (∀ x, 0 < f x → x ∈ Set.Icc l r) →
    ∃ s, A.cut s ∧ (∀ x, A.val s x g = f x) ∧ ∀ x j, j ≠ g → A.val s x j = 0

namespace Functions
variable (F : Functions A)
include F

theorem single (g : G) (l r u : ℝ) (lr : l ≤ r)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (nn : ∀ x, 0 ≤ f x)
    (sz : ∀ x, 0 < f x → x ∈ Set.Icc l r ∧ f x ≤ u) :
    ∃ s, ribbon A s l r u g ∧ (∀ x, A.val s x g = f x) ∧
      ∀ x j, j ≠ g → A.val s x j = 0 := by
  obtain ⟨s,cut,val,off⟩ := F.includeFn f g l r hf nn (fun x h => (sz x h).1)
  refine ⟨s,⟨cut,lr,?_⟩,val,off⟩
  intro x j h
  by_cases ej : j = g
  · subst j
    rw [val] at h ⊢
    exact ⟨(sz x h).1.1,(sz x h).1.2,rfl,(sz x h).2⟩
  · exact (ne_of_gt h (off x j ej)).elim

theorem plateau (l r u ε : ℝ) (g : G) (hl : l ≤ r) (hu : 0 < u) (he : 0 < ε) :
    ∃ s, ribbon A s (l-ε) (r+ε) u g ∧ ∀ x, l ≤ x → x ≤ r → A.val s x g = u := by
  let a (x : ℝ) := (x-(l-ε))/ε
  let b (x : ℝ) := (r+ε-x)/ε
  let f (x : ℝ) := u * smoothTransition (a x) * smoothTransition (b x)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const ε))).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))
  have nn (x : ℝ) : 0 ≤ f x := mul_nonneg
    (mul_nonneg hu.le (smoothTransition.nonneg _)) (smoothTransition.nonneg _)
  have sz (x : ℝ) (hx : 0 < f x) : x ∈ Set.Icc (l-ε) (r+ε) ∧ f x ≤ u := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_contra! h
      have e : a x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) he.le
      simp [f,smoothTransition.zero_of_nonpos e] at hx
    · by_contra! h
      have e : b x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) he.le
      simp [f,smoothTransition.zero_of_nonpos e] at hx
    · exact (mul_le_of_le_one_right (mul_nonneg hu.le (smoothTransition.nonneg _))
        (smoothTransition.le_one _)).trans (mul_le_of_le_one_right hu.le (smoothTransition.le_one _))
  obtain ⟨s,band,v,_⟩ := F.single g _ _ _ (by linarith : l-ε ≤ r+ε) f hf nn sz
  refine ⟨s,band,?_⟩
  intro x h₁ h₂
  have a₁ : 1 ≤ a x := (one_le_div he).mpr (by linarith)
  have b₁ : 1 ≤ b x := (one_le_div he).mpr (by linarith)
  simp [v,f,smoothTransition.one_of_one_le a₁,smoothTransition.one_of_one_le b₁]

/-- Split a low function by repeated overlapping smooth cutoffs. Each
recursive step shortens the remaining interval by ε/2, not by ε. -/
theorem localize (R ε : ℝ) (he : 0 < ε) (g : G) (k : ℕ)
    (l : ℝ) (hl : 1 ≤ l) (lr : l ≤ R) (span : R-l ≤ k*(ε/2))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (nn : ∀ x, 0 ≤ f x)
    (sz : ∀ x, 0 < f x → x ∈ Set.Icc l R ∧ f x ≤ ε) :
    ∃ L : List S, L ≠ [] ∧ (∀ t ∈ L, small A R ε t) ∧
      (∀ x, A.val L.sum x g = f x) ∧ ∀ x j, j ≠ g → A.val L.sum x j = 0 := by
  induction k generalizing l f with
  | zero =>
    obtain ⟨a,h,v,e⟩ := F.single g _ _ _ lr _ hf nn sz
    refine ⟨[a],by simp,?_,by simpa using v,by simpa using e⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨l,R,g,hl,le_rfl,by simp at span; linarith,h⟩
  | succ k ih =>
    by_cases done : R-l ≤ ε
    · obtain ⟨a,h,v,e⟩ := F.single g _ _ _ lr _ hf nn sz
      refine ⟨[a],by simp,?_,by simpa using v,by simpa using e⟩
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨l,R,g,hl,le_rfl,done,h⟩
    let m := l+ε/2
    let a (x : ℝ) := (x-m)/(ε/2)
    let b (x : ℝ) := smoothTransition (a x)
    have hb : ContDiff ℝ ∞ b :=
      smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have pos (x) : 0 ≤ b x := smoothTransition.nonneg _
    have low (x) : b x ≤ 1 := smoothTransition.le_one _
    have left (x : ℝ) (p : 0 < f x * (1-b x)) :
        x ∈ Set.Icc l (l+ε) ∧ f x * (1-b x) ≤ ε := by
      have q : f x * (1-b x) ≤ f x := mul_le_of_le_one_right (nn _) (by linarith [pos x])
      obtain ⟨⟨lo,_⟩,up⟩ := sz x (p.trans_le q)
      refine ⟨⟨lo,?_⟩,q.trans up⟩
      by_contra! h
      have a₁ : 1 ≤ a x := (one_le_div (half_pos he)).mpr (by unfold m; linarith)
      simp [b,smoothTransition.one_of_one_le a₁] at p
    have right (x : ℝ) (p : 0 < f x * b x) :
        x ∈ Set.Icc m R ∧ f x * b x ≤ ε := by
      have q : f x * b x ≤ f x := mul_le_of_le_one_right (nn _) (low _)
      obtain ⟨⟨_,hi⟩,up⟩ := sz x (p.trans_le q)
      refine ⟨⟨?_,hi⟩,q.trans up⟩
      by_contra! h
      have a₀ : a x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (half_pos he).le
      simp [b,smoothTransition.zero_of_nonpos a₀] at p
    obtain ⟨s,band,v,e⟩ := F.single g l (l+ε) ε (by linarith) _
      (hf.mul (contDiff_const.sub hb)) (fun x => mul_nonneg (nn _) (sub_nonneg.mpr (low _))) left
    obtain ⟨L,_,pieces,w,q⟩ := ih m (by unfold m; linarith) (by unfold m; linarith)
      (by push_cast at span; unfold m; linarith) _ (hf.mul hb)
      (fun x => mul_nonneg (nn _) (pos _)) right
    refine ⟨s::L,by simp,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact ⟨l,l+ε,g,hl,by linarith,by linarith,band⟩
      exact pieces _ mem
    · intro x
      rw [List.sum_cons,F.add,v,w]
      ring
    · intro x j hj
      rw [List.sum_cons,F.add,e _ _ hj,q _ _ hj,zero_add]

theorem zero (x : ℝ) (g : G) : A.val 0 x g = 0 := by
  have e := F.add 0 0 x g
  rw [zero_add] at e
  linarith

theorem scale (n : ℕ) (s : S) (x : ℝ) (g : G) :
    A.val (n • s) x g = n * A.val s x g := by
  induction n with
  | zero => simp [F.zero]
  | succ n ih => rw [succ_nsmul,F.add,ih]; push_cast; ring

theorem splitColor (R ε : ℝ) (hr : 1 ≤ R) (he : 0 < ε)
    (s : S) (cs : A.cut s) (ws : window A s 1 R) (g : G) :
    ∃ L : List S, L ≠ [] ∧ (∀ t ∈ L, small A R ε t) ∧
      (∀ x, A.val L.sum x g = A.val s x g) ∧ ∀ x j, j ≠ g → A.val L.sum x j = 0 := by
  obtain ⟨z,_,max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hr)
    (F.smooth s cs g).continuous.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (A.val s z g / ε)
  have pn : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (F.nn _ cs _ _) he.le) hn
  have nz : n ≠ 0 := by exact_mod_cast pn.ne'
  let f (x : ℝ) := A.val s x g / (n:ℝ)
  have sz (x : ℝ) (p : 0 < f x) : x ∈ Set.Icc 1 R ∧ f x ≤ ε := by
    have hx : 0 < A.val s x g := (div_pos_iff_of_pos_right pn).mp p
    have ix : x ∈ Set.Icc 1 R := ws _ _ hx
    refine ⟨ix,(div_le_iff₀ pn).mpr ?_⟩
    have up : A.val s x g ≤ A.val s z g := max ix
    linarith only [up,(div_lt_iff₀ he).mp hn]
  obtain ⟨k,hk⟩ := exists_nat_ge ((R-1)/(ε/2))
  obtain ⟨L,ne,sm,v,off⟩ := F.localize R ε he g k 1 le_rfl hr ((div_le_iff₀ (half_pos he)).mp hk)
    f ((F.smooth _ cs g).div_const _) (fun _ => div_nonneg (F.nn _ cs _ _) pn.le) sz
  refine ⟨(List.replicate n L).flatten,?_,?_,?_,?_⟩
  · exact fun e => ne ((List.flatten_eq_nil_iff.mp e) _ (List.mem_replicate.mpr ⟨nz,rfl⟩))
  · intro t ht
    obtain ⟨m,hm,h⟩ := List.mem_flatten.mp ht
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
    exact sm _ h
  · intro x
    rw [List.sum_flatten,List.map_replicate,List.sum_replicate,F.scale,v]
    exact mul_div_cancel₀ _ pn.ne'
  · intro x j hj
    rw [List.sum_flatten,List.map_replicate,List.sum_replicate,F.scale,off _ _ hj,mul_zero]

theorem partition [Finite G] (s : S) (R ε : ℝ) (hr : 1 ≤ R) (he : 0 < ε)
    (cs : A.cut s) (ws : window A s 1 R) :
    ∃ L : List S, L ≠ [] ∧ L.sum = s ∧ ∀ t ∈ L, small A R ε t := by
  classical
  letI := Fintype.ofFinite G
  have aux (J : Finset G) : ∃ L : List S, (J.Nonempty → L ≠ []) ∧
      (∀ t ∈ L, small A R ε t) ∧
      ∀ x g, A.val L.sum x g = if g ∈ J then A.val s x g else 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp,by simp [F.zero]⟩
    | @insert g J hj ih =>
      obtain ⟨L,_,hL,v⟩ := ih
      obtain ⟨M,ne,hM,w,off⟩ := F.splitColor R ε hr he s cs ws g
      refine ⟨M ++ L,by simp [ne],?_,?_⟩
      · intro t ht
        exact (List.mem_append.mp ht).elim (hM _) (hL _)
      · intro x i
        rw [List.sum_append,F.add,v]
        by_cases e : i = g
        · subst i; simp [hj,w]
        · simp [off _ _ e,e]
  obtain ⟨L,ne,hL,v⟩ := aux univ
  exact ⟨L,ne univ_nonempty,F.ext fun x g => by simpa using v x g,hL⟩

theorem operations [Finite G] : SmoothOps A := ⟨F.partition,F.plateau⟩

end Functions
end ATG.Cycle.Fine
