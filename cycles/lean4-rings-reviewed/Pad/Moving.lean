import Pad.Pieces

/-! Translate an entire allowance. The two switches are supported on
opposite sides of T with a gap of two. The component seams of a
switch may overlap, as permitted by the definition of an allowance. -/
set_option autoImplicit false
noncomputable section
open Real Filter Topology ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
    {a b T : ℝ} {k : ℕ} {C : ℕ → ℝ} {f : Test G} {x : Signed G}

def TwoEnds (y : Signed G) (a T c : ℝ) :=
  |(seam G).μ y| ≤ c * exp (a * |T| - T/2) ∧
  |(seam G).ν y| ≤ c * exp (a * |T| + T/2)

theorem TwoEnds.add {y z : Signed G} {c : ℝ}
    (hy : TwoEnds y a T c) (hz : TwoEnds z a T c) : TwoEnds (y+z) a T (2*c) := by
  simp only [TwoEnds,map_add,two_mul,add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add hy.1 hz.1),
    (abs_add_le _ _).trans (add_le_add hy.2 hz.2)⟩

theorem Interpolate.moving_switch (I : Interpolate (SamePacket D) a b (3/2) k C)
    (hb : 1/2 < b) (hf : Decay a f) (e : packet D f = D.fourier x) (T : ℝ) (d : Bool) :
    ∃ y, Switch D x y ∧ (∀ g, tsupport (y g).val ⊆ ray d T) ∧
      TwoEnds y a T (2*scale a b k C f) := by
  obtain ⟨p,hp,sp⟩ := I T _ (room d T) f hf
  obtain ⟨q,hq,sq⟩ := I T _ (room d T) (-f) hf.neg
  have v := hq.fourier hb sq
  rw [packet_neg,e] at v
  have hz : TwoEnds (hq.toSeam hb) a T (scale a b k C f) := by
    simpa only [scale,paperSize_neg] using hq.masses hf.neg hb
  refine ⟨hp.toSeam hb + hq.toSeam hb,
    ⟨_,_,hp.effective hb,hq.effective hb,(hp.fourier hb sp).trans e,v,rfl⟩,?_,
    TwoEnds.add (hp.masses hf hb) hz⟩
  intro g
  apply closure_minimal _ (room d T).closed
  intro t ht
  by_contra hn
  have u : (hp.toSeam hb g).val t = 0 := by_contra fun h =>
    hn (hp.support hb g (subset_tsupport _ h))
  have w : (hq.toSeam hb g).val t = 0 := by_contra fun h =>
    hn (hq.support hb g (subset_tsupport _ h))
  apply ht
  change (hp.toSeam hb g).val t + (hq.toSeam hb g).val t = 0
  rw [u,w,add_zero]

theorem Interpolate.moving (I : Interpolate (SamePacket D) a b (3/2) k C)
    (ha : a < 1/2) (hb : 1/2 < b) (hf : Decay a f) (e : packet D f = D.fourier x) :
    ∃ v : ℝ → Signed G,
      (∀ T, Allowance D x (v T) ∧ TwoEnds (v T) a T (4*scale a b k C f)) ∧
      Tendsto (fun T => (seam G).μ (v T)) atTop (𝓝 0) ∧
      Tendsto (fun T => (seam G).ν (v T)) atBot (𝓝 0) := by
  choose l h s u using fun T => I.moving_switch hb hf e T true
  choose r k' t w using fun T => I.moving_switch hb hf e T false
  have m (T : ℝ) : TwoEnds (l T+r T) a T (4*scale a b k C f) := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
    exact (u T).add (w T)
  refine ⟨fun T => l T+r T,fun T => ⟨⟨_,_,h T,k' T,?_,rfl⟩,m T⟩,
    squeezed ((right_rate a).mpr ha) _ (fun T => (m T).1),
    squeezed ((left_rate a).mpr ha) _ (fun T => (m T).2)⟩
  rintro g x ⟨p,q⟩
  exact Set.disjoint_left.mp (ray_disjoint T)
    (s T g (subset_tsupport _ (ne_of_gt p))) (t T g (subset_tsupport _ (ne_of_gt q)))

end Quantitative
