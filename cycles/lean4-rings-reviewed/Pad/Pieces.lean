import Pad.Switch

/-! The individual parts of an allowance inherit both endpoint bounds.
Noncompact effective seams are allowed. -/
set_option autoImplicit false
noncomputable section
open Real Finset MeasureTheory ATG.Cycle.Fine.Analytic
namespace Quantitative
variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
    {r s : ℝ} {x y z : Signed G}

omit [Group G] [Fintype G] in
theorem eff_add (h : Effective x) (g : Effective y) : Effective (x+y) :=
  fun i t => add_nonneg (h i t) (g i t)

theorem switch_eff (h : Switch D x y) : Effective y := by
  obtain ⟨p,q,hp,hq,_,_,rfl⟩ := h
  exact eff_add hp hq

omit [Group G] in
theorem mean_nonneg (h : Effective x) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ average G s hs x := by
  change 0 ≤ (Fintype.card G:ℝ)⁻¹ * ∑ g, moment s hs (x g)
  exact mul_nonneg (by positivity) (sum_nonneg fun g _ =>
    integral_nonneg fun t => mul_nonneg (exp_pos _).le (h g t))

theorem endpoints_nonneg (h : Effective x) :
    0 ≤ (seam G).μ x ∧ 0 ≤ (seam G).ν x :=
  ⟨mean_nonneg h ⟨le_rfl,zero_le_one⟩,mean_nonneg h ⟨zero_le_one,le_rfl⟩⟩

theorem split_cheap (h : Effective y) (k : Effective z) (b : cheap (y+z) r) :
    cheap y r ∧ cheap z r := by
  obtain ⟨p,q⟩ := endpoints_nonneg h
  obtain ⟨u,v⟩ := endpoints_nonneg k
  obtain ⟨m,n⟩ := b
  rw [map_add,abs_of_nonneg (add_nonneg p u)] at m
  rw [map_add,abs_of_nonneg (add_nonneg q v)] at n
  simp only [cheap,abs_of_nonneg p,abs_of_nonneg q,abs_of_nonneg u,abs_of_nonneg v]
  exact ⟨⟨(le_add_of_nonneg_right u).trans m,(le_add_of_nonneg_right v).trans n⟩,
    (le_add_of_nonneg_left p).trans m,(le_add_of_nonneg_left q).trans n⟩

theorem pick_parts (h : Allowance D x y) (b : cheap y r) :
    ∃ u v l, Effective u ∧ Effective v ∧ Switch D x l ∧ y = u+v+l ∧
      D.fourier u = D.fourier x ∧ D.fourier v = -D.fourier x ∧ cheap u r ∧ cheap v r := by
  obtain ⟨p,l,hp,hl,_,rfl⟩ := h
  have m := (split_cheap (switch_eff hp) (switch_eff hl) b).1
  obtain ⟨u,v,hu,hv,e,g,rfl⟩ := hp
  exact ⟨u,v,l,hu,hv,hl,rfl,e,g,split_cheap hu hv m⟩

theorem cheap_mono (h : cheap x r) (e : r ≤ s) : cheap x s :=
  ⟨h.1.trans e,h.2.trans e⟩

end Quantitative
