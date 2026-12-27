import ATG.Triangle

/-! Auxiliary count networks and the lower bound under the symmetry
restriction. Feasibility of the required count triples is proved using
actual binary words. -/
set_option autoImplicit false
namespace ATG.Triangle
open Finset Matrix
variable {n : ℕ} {R : Type} [CommRing R]

theorem agree_bd (x y : Word n) : agree x y ≤ n := by
  unfold agree
  simpa using (sum_le_sum (s := univ) (f := fun i => if x i = y i then 1 else 0)
    (g := fun _ => (1 : ℕ)) (by intro i _; dsimp; split <;> simp))

def label (x y : Word n) : Fin (n+1) := ⟨agree x y, Nat.lt_succ_of_le (agree_bd x y)⟩

/-- Each physical output fixes the three principal labels. Only the
two extra labels have to be summed over. -/
theorem auxiliary (t : R) (i j k : Word n) :
    (∑ u : Fin (n+1), ∑ v : Fin (n+1),
      (if u = label i j then (1:R) else 0) * (if v = label j k then 1 else 0) *
      (if n ≤ u.val + v.val + agree k i then t^(u.val + v.val + agree k i - n) else 0))
      = t^(2*hit i j k) := by
  rw [Finset.sum_eq_single (label i j)]
  · rw [Finset.sum_eq_single (label j k)]
    · simp [label,count]
    · intro v _ hv; simp [hv]
    · simp
  · intro u _ hu; simp [hu]
  · simp

def feasible (n a b c d : ℕ) :=
  ∃ i j k : Word n, hit i j k = a ∧ agree i j = a+b ∧ agree j k = a+c ∧ agree k i = a+d

theorem words (n a b c d : ℕ) (total : a+b+c+d = n) : feasible n a b c d := by
  induction n generalizing a b c d with
  | zero =>
    refine ⟨fun _ => false,fun _ => false,fun _ => false,?_⟩
    simp [hit,agree]
    omega
  | succ n ih =>
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        by_cases hc : c = 0
        · subst c
          obtain ⟨i,j,k,h,u,v,w⟩ := ih 0 0 0 (d-1) (by omega)
          refine ⟨Fin.cons false i, Fin.cons true j, Fin.cons false k,?_⟩
          simp only [hit,agree,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          unfold hit at h
          unfold agree at u v w
          simp [h,u,v,w]; omega
        · obtain ⟨i,j,k,h,u,v,w⟩ := ih 0 0 (c-1) d (by omega)
          refine ⟨Fin.cons true i, Fin.cons false j, Fin.cons false k,?_⟩
          unfold hit at h
          unfold agree at u v w
          simp only [hit,agree,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          simp [h,u,v,w]; omega
      · obtain ⟨i,j,k,h,u,v,w⟩ := ih 0 (b-1) c d (by omega)
        refine ⟨Fin.cons false i, Fin.cons false j, Fin.cons true k,?_⟩
        unfold hit at h
        unfold agree at u v w
        simp only [hit,agree,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
        simp [h,u,v,w]; omega
    · obtain ⟨i,j,k,h,u,v,w⟩ := ih (a-1) b c d (by omega)
      refine ⟨Fin.cons false i, Fin.cons false j, Fin.cons false k,?_⟩
      unfold hit at h
      unfold agree at u v w
      simp only [hit,agree,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      simp [h,u,v,w]; omega

def Restricted {a b : ℕ} (n : ℕ) (t : R) (f : ℕ → Fin a → R)
    (g : ℕ → Fin b → R) (H : ℕ → Fin a → Fin b → R) :=
  ∀ i j k : Word n, (∑ l, ∑ r, f (agree i j) l * H (agree k i) l r * g (agree j k) r)
    = t^(2 * hit i j k)

theorem boundFirst {a b : ℕ} (t : R) (ht : ¬ IsUnit t) (f : ℕ → Fin a → R)
    (g : ℕ → Fin b → R) (H : ℕ → Fin a → Fin b → R) (h : Restricted n t f g H) :
    n / 3 + 1 ≤ a := by
  classical
  obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal (Ideal.span ({t} : Set R))
    (mt Ideal.span_singleton_eq_top.mp ht)
  letI := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have hz : φ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span (by simp)))
  let m := n / 3
  let U : Matrix (Fin (m+1)) (Fin a) (R ⧸ I) := of fun s l => φ (f (2*s.val) l)
  let V : Matrix (Fin a) (Fin (m+1)) (R ⧸ I) :=
    of fun l r => φ (∑ k, H (n-m-2*r.val) l k * g m k)
  have entry (s r : Fin (m+1)) (le : r.val ≤ s.val) :
      (U * V) s r = (0:R ⧸ I) ^ (2 * (s.val-r.val)) := by
    have sm : s.val ≤ m := Nat.le_of_lt_succ s.isLt
    have mn : 3*m ≤ n := by unfold m; omega
    obtain ⟨i,j,k,ha,hb,hc,hd⟩ := words n (s.val-r.val) (s.val+r.val) (m-s.val+r.val)
      (n-m-s.val-r.val) (by omega)
    have hu : agree i j = 2*s.val := by omega
    have hv : agree j k = m := by omega
    have hw : agree k i = n-m-2*r.val := by omega
    have eq := congrArg φ (h i j k)
    rw [hu,hv,hw,ha,map_pow,hz] at eq
    simpa only [Matrix.mul_apply, U,V, of_apply,map_sum,map_mul,Finset.mul_sum,mul_assoc] using eq
  have unit : IsUnit (U * V) := by
    apply nonsingular _ Fin.val
    · intro s
      simp [entry s s le_rfl]
    · intro s r nz ne
      by_contra! bad
      have lt : r.val < s.val := lt_of_le_of_ne bad (fun e => ne (Fin.ext e.symm))
      exact nz ((entry s r bad).trans (zero_pow (by omega)))
  simpa [m] using factor_bound U V unit

theorem restrictedBounds {a b : ℕ} (t : R) (ht : ¬ IsUnit t) (f : ℕ → Fin a → R)
    (g : ℕ → Fin b → R) (H : ℕ → Fin a → Fin b → R) (h : Restricted n t f g H) :
    n / 3 + 1 ≤ a ∧ n / 3 + 1 ≤ b := by
  refine ⟨boundFirst t ht f g H h, boundFirst (n := n) t ht g f (fun w r l => H w l r) ?_⟩
  intro i j k
  have ha (u v : Word n) : agree u v = agree v u := by simp [agree,eq_comm]
  have hh : hit k j i = hit i j k := by
    apply sum_congr rfl
    intro r _
    cases k r <;> cases j r <;> cases i r <;> decide
  have e := h k j i
  rw [ha k j,ha i k,ha j i,hh] at e
  rw [sum_comm,← e]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intros
  ring
end ATG.Triangle
