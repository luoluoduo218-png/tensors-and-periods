import ATG.Cutoff
import ATG.Cohomology

/-! Vol. I int:allowance. Two disjoint switches, four effective lifts.
The incoming mass at the closing edge changes orientation. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle.Fine.Analytic
variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}

def Facing (left : Bool) (a : Signed G) :=
  Effective a ∧ ∀ g x, 0 < (a g).val x → if left then x ≤ -1 else 1 ≤ x

omit [Group G] [Fintype G] in
theorem Facing.add {d} {a b : Signed G} (h : Facing d a) (k : Facing d b) : Facing d (a+b) := by
  refine ⟨fun g t => add_nonneg (h.1 g t) (k.1 g t),?_⟩
  intro g t p
  change 0 < (a g).val t + (b g).val t at p
  rcases lt_or_ge 0 ((a g).val t) with ha|ha
  · exact h.2 g t ha
  exact k.2 g t (by linarith)

def cheap (a : Signed G) (r : ℝ) := |(seam G).μ a| ≤ r ∧ |(seam G).ν a| ≤ r

theorem cheap.add {a b : Signed G} {r s : ℝ} (h : cheap a r) (k : cheap b s) :
    cheap (a+b) (r+s) := by
  simp only [cheap,map_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1),(abs_add_le _ _).trans (add_le_add h.2 k.2)⟩

structure Padding (B : Control D) where
  C : ℝ
  nn : 0 ≤ C
  lift : ∀ (d : Bool) (a : Signed G) r, Jet B.k a r →
    ∃ y, Facing d y ∧ D.fourier y = D.fourier a ∧ cheap y (C*r)

def Switch (D : Spectrum G Ω) (x s : Signed G) := ∃ a b, Effective a ∧ Effective b ∧
  D.fourier a = D.fourier x ∧ D.fourier b = -D.fourier x ∧ s = a+b

def Allowance (D : Spectrum G Ω) (x u : Signed G) := ∃ l r, Switch D x l ∧ Switch D x r ∧
  (∀ g t, ¬ (0 < (l g).val t ∧ 0 < (r g).val t)) ∧ u = l+r

def charges (x : Edge n → Signed G) (j : Edge n) :=
  src (seam G) j (x j) + incoming (seam G) j (x (prev n j))

def inc (i : Edge n) (a : Signed G) := charges (Pi.single i a)

theorem cheap.edge {a : Signed G} {r : ℝ} (h : cheap a r) (j : Edge n) :
    |src (seam G) j a| ≤ r ∧ |incoming (seam G) j a| ≤ r := by
  unfold src incoming dst
  constructor <;> split <;> first | exact h.1 | exact h.2

theorem charges_le {x : Edge n → Signed G} {r : ℝ} (h : ∀ i, cheap (x i) r) (j : Edge n) :
    |charges x j| ≤ r+r :=
  (abs_add_le _ _).trans (add_le_add ((h j).edge j).1 ((h (prev n j)).edge j).2)

theorem inc_le {a : Signed G} {r : ℝ} (hr : 0 ≤ r) (h : cheap a r) (i : Edge n) :
    ‖inc i a‖ ≤ r+r := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hr hr)).mpr
  intro j
  apply charges_le
  intro u
  by_cases e : u = i
  · subst u
    simpa
  simp [Pi.single_eq_of_ne e,cheap,hr]

namespace Padding
variable {B : Control D} (T : Padding B)

def K := 16*T.C
theorem k0 : 0 ≤ T.K := mul_nonneg (by norm_num) T.nn

theorem representative (x : Signed G) :
    ∃ a r, D.fourier a = D.fourier x ∧ Jet B.k a r ∧ r ≤ 2*‖B.P x‖ := by
  rcases (norm_nonneg (B.P x)).eq_or_lt with e|p
  · have h := norm_eq_zero.mp e.symm
    have m : D.fourier x = 0 := by
      rw [← B.rep,show B.project x = 0 from h,map_zero]
    exact ⟨0,0,by rw [map_zero,m],Jet.zero,by positivity⟩
  obtain ⟨a,r,w,h,u⟩ := B.cheaper (B.P x) (show ‖B.P x‖ < 2*‖B.P x‖ by linarith)
  exact ⟨a,r,congrArg B.raw w,h,u.le⟩

theorem supported (i : Edge n) (x : Signed G) :
    ∃ y, Supported i y ∧ B.P y = B.P x ∧ ‖inc i y‖ ≤ T.K * ‖B.P x‖ := by
  obtain ⟨a,r,e,h,u⟩ := representative (B:=B) x
  obtain ⟨y,f,w,v⟩ := T.lift (decide (i = close n)) a r h
  refine ⟨y,by simpa [Facing,Supported] using f,B.inject (w.trans e),?_⟩
  apply (inc_le (mul_nonneg T.nn h.1) v i).trans
  unfold K
  nlinarith [mul_le_mul_of_nonneg_left u T.nn,mul_nonneg T.nn (norm_nonneg (B.P x))]

theorem switch (d : Bool) (x : Signed G) :
    ∃ y, Switch D x y ∧ Facing d y ∧ cheap y (4*T.C*‖B.P x‖) := by
  obtain ⟨a,r,e,h,u⟩ := representative (B:=B) x
  obtain ⟨p,f,w,v⟩ := T.lift d a r h
  have ht : Jet B.k (-a) r := by
    have k := h.scale (-1 : ℝ)
    rw [neg_one_smul ℝ a,norm_neg,norm_one,one_mul] at k
    exact k
  obtain ⟨q,g,z,b⟩ := T.lift d (-a) r ht
  refine ⟨p+q,⟨p,q,f.1,g.1,w.trans e,by rw [z,map_neg,e],rfl⟩,f.add g,?_⟩
  have k : T.C*r + T.C*r ≤ 4*T.C*‖B.P x‖ := by linarith [mul_le_mul_of_nonneg_left u T.nn]
  exact ⟨(v.add b).1.trans k,(v.add b).2.trans k⟩

theorem allowance (x : Signed G) :
    ∃ y, Allowance D x y ∧ cheap y (8*T.C*‖B.P x‖) := by
  obtain ⟨p,h,ph,c⟩ := T.switch true x
  obtain ⟨q,k,qh,d⟩ := T.switch false x
  refine ⟨p+q,⟨p,q,h,k,?_,rfl⟩,?_⟩
  · rintro g t ⟨u,v⟩
    have l : t ≤ -1 := ph.2 g t u
    have r : 1 ≤ t := qh.2 g t v
    linarith
  · convert c.add d using 1
    ring

theorem rim (x : Edge n → Signed G) :
    ∃ y, (∀ i, Allowance D (x i) (y i)) ∧ ∀ i, charges y i ≤ T.K*‖packet B.P x‖ := by
  choose y m c using fun i => T.allowance (x i)
  have sup (i : Edge n) : cheap (y i) (8*T.C*‖packet B.P x‖) := by
    have e : ‖B.P (x i)‖ ≤ ‖packet B.P x‖ := norm_le_pi_norm (packet B.P x) i
    have u := mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) T.nn)
    exact ⟨(c i).1.trans u,(c i).2.trans u⟩
  refine ⟨y,m,fun i => (le_abs_self _).trans ((charges_le sup i).trans (le_of_eq ?_))⟩
  unfold K
  ring

end Padding
end ATG.Cycle.Fine.Analytic
