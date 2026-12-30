import Pad.ShiftWidth

/-! The two forests of §3. The proof never assumes invariance under
a change of representative. Only one actual signed edge is changed. -/
set_option autoImplicit false
noncomputable section
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}
    {r s δ : ℝ} {L : Level G} {R : Complexes n (seam G) L}
    {x : Edge n → Signed G} {i : Edge n} {y : Signed G} {w v : Edge n → ℝ}

theorem hzero_sub (R : Complexes n (seam G) L) (w : Edge n → ℝ)
    (x : Edge n → Signed G) (i : Edge n) (hy : Effective y) :
    hzero R (w - inc i y) (Function.update x i (x i-y)) ≤ hzero R w x := by
  have u := hzero_mono R (w - inc i y) (Function.update x i (x i-y)) i hy
  rw [sub_add_cancel,Function.update_self,sub_add_cancel,Function.update_idem,
    Function.update_eq_self] at u
  exact u

theorem bracket (e : EulerData R D s) (h : Inertia R D)
    (norm : ∑ a, L.archWeight a = 1) (p : ∀ j, Paid D (x j) r)
    (hδ : 0 ≤ δ) (le : δ ≤ r) (q : Paid D (x i) δ) :
    ∃ (a b : Signed G) (u v : Edge n → ℝ), D.fourier a = 0 ∧ D.fourier b = 0 ∧
      Around r δ u ∧ Around r δ v ∧
      s * intrinsic D u (Function.update x i a) ≤ χ R (flat n r) x ∧
      χ R (flat n r) x ≤ s * intrinsic D v (Function.update x i b) := by
  obtain ⟨z,al,b⟩ := q
  obtain ⟨u,v,_,hu,hv,_,_,ep,en,cu,cv⟩ := pick_parts al b
  have hr := hδ.trans le
  let w := flat n r
  have U : D.fourier (x i-u) = 0 := by rw [map_sub,ep,sub_self]
  have V : D.fourier (x i+v) = 0 := by rw [map_add,en,add_neg_cancel]
  have l := (around_inc hδ cu r i).1
  have t := (around_inc hδ cv r i).2
  have left := regular_width e h norm (free_update p hr U i) (l.large le)
  have right := regular_width e h norm (free_update p hr V i) (t.large le)
  have mid : χ R w x = hzero R w x :=
    regular_width e h norm p (by intro j; unfold w flat; linarith)
  have f := e.forest (w - inc i u) (Function.update x i (x i-u)) i
    (by rw [Function.update_self,U])
  have g := e.forest (w + inc i v) (Function.update x i (x i+v)) i
    (by rw [Function.update_self,V])
  refine ⟨_,_,_,_,U,V,l,t,?_,?_⟩
  · rw [← f,left,mid]
    exact hzero_sub R w x i hu
  · rw [← g,right,mid]
    exact hzero_mono R w x i hv

end Quantitative
