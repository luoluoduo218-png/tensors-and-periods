import Pad.Euler
import Pad.Pieces

/-! For an edge with a cheap allowance, move it to a null packet in
either direction. The adjusted widths stay large simultaneously. -/
set_option autoImplicit false
noncomputable section
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}
    {r s δ : ℝ} {L : Level G} {R : Complexes n (seam G) L}
    {x : Edge n → Signed G} {i : Edge n} {y : Signed G} {w v : Edge n → ℝ}

def Paid (D : Spectrum G Ω) (x : Signed G) (r : ℝ) :=
  ∃ u, Allowance D x u ∧ cheap u r

theorem free_at_zero (h : D.fourier y = 0) (hr : 0 ≤ r) : Paid D y r := by
  have he : Effective (0 : Signed G) := fun _ _ => le_rfl
  have p : Switch D y 0 := ⟨0,0,he,he,by rw [h,map_zero],by rw [h,map_zero,neg_zero],
    (add_zero _).symm⟩
  refine ⟨0,⟨0,0,p,p,?_,(add_zero _).symm⟩,?_⟩
  · rintro g t ⟨u,_⟩
    exact (lt_irrefl (0:ℝ)) u
  · simp [cheap,hr]

theorem free_update (p : ∀ j, Paid D (x j) r) (hr : 0 ≤ r) (h : D.fourier y = 0) (i : Edge n) :
    ∀ j, Paid D (Function.update x i y j) r := by
  intro j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact free_at_zero h hr
  rw [Function.update_of_ne e]
  exact p _

theorem regular_width (e : EulerData R D s) (h : Inertia R D)
    (norm : ∑ a, L.archWeight a = 1) (p : ∀ j, Paid D (x j) r) (w0 : ∀ j, r+r ≤ w j) :
    χ R w x = hzero R w x := by
  choose u hu bu using p
  have hi : Wide D L 0 (normalForm L w x) := by
    refine rim_wide _ rfl u hu ?_
    rw [full_normal norm]
    exact fun j => (le_abs_self _).trans ((charges_le bu j).trans (w0 j))
  have q := e.widths 0 (normalForm L w x) rfl
  rw [full_normal norm,R.of_wide _ (fun j hj _ => h 0 _ hi j (by omega))] at q
  exact q.symm

def flat (n : ℕ) (r : ℝ) : Edge n → ℝ := fun _ => 4*r+1

def Around (r δ : ℝ) (v : Edge n → ℝ) :=
  ∀ j, |flat n r j - v j| ≤ δ+δ

theorem Around.large (h : Around r δ v) (le : δ ≤ r) (j : Edge n) :
    r+r ≤ v j := by
  have q := (abs_le.mp (h j)).2
  unfold flat at q
  linarith

theorem Around.bounded (h : Around r δ v) (le : δ ≤ r) (hr : 0 ≤ r) (j : Edge n) :
    |v j| ≤ 6*r+1 := by
  have q := (abs_le.mp (h j)).1
  unfold flat at q
  exact abs_le.mpr ⟨by linarith [h.large le j],by linarith⟩

theorem around_inc (hδ : 0 ≤ δ) (b : cheap y δ) (r : ℝ) (i : Edge n) :
    Around r δ (flat n r - inc i y) ∧ Around r δ (flat n r + inc i y) := by
  have h (j : Edge n) : |inc i y j| ≤ δ+δ :=
    (norm_le_pi_norm (inc i y) j).trans (inc_le hδ b i)
  constructor <;> intro j
  · simpa only [Pi.sub_apply,sub_sub_cancel] using h j
  · simpa only [Pi.add_apply,sub_add_cancel_left,abs_neg] using h j

end Quantitative
