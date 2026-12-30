import Pad.Lift

/-! A second route, bypassing Padding and Control. Four applications to
the balanced representative give the first assertion of int:rrpacket. -/
set_option autoImplicit false
noncomputable section
open ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
  {a : ℝ} {k : ℕ} {C : ℕ → ℝ} {x y : Signed G} {f : Test G}

omit [Group G] [Fintype G] in
theorem closed_side {d : Bool} (h : Facing d y) (g : G) :
    tsupport (y g).val ⊆ ray d 0 := by
  apply closure_minimal _ (room d 0).closed
  intro t ht
  have e := h.2 g t (lt_of_le_of_ne' (h.1 g t) ht)
  cases d <;> simpa [ray] using e

theorem switch_null (h : Switch D x y) : D.fourier y = 0 := by
  obtain ⟨p,q,_,_,u,v,rfl⟩ := h
  rw [map_add,u,v,add_neg_cancel]

theorem Interpolate.switch (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (hf : Decay a f) (e : packet D f = D.fourier x) (d : Bool) :
    ∃ y, Switch D x y ∧ Facing d y ∧ cheap y (2 * liftCost C * paperSize a k f) := by
  obtain ⟨p,hp,u,bp⟩ := I.lift d hf
  obtain ⟨q,hq,v,bq⟩ := I.lift d hf.neg
  rw [packet_neg,e] at v
  rw [paperSize_neg] at bq
  refine ⟨p+q,⟨p,q,hp.1,hq.1,u.trans e,v,rfl⟩,hp.add hq,?_⟩
  rw [two_mul,add_mul]
  exact bp.add bq

theorem Interpolate.four (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (hf : Decay a f) (e : packet D f = D.fourier x) :
    ∃ l r, Switch D x l ∧ Switch D x r ∧
      (∀ g j, Disjoint (tsupport (l g).val) (tsupport (r j).val)) ∧
      D.fourier l = 0 ∧ D.fourier r = 0 ∧
      Allowance D x (l+r) ∧ cheap (l+r) (4 * liftCost C * paperSize a k f) := by
  obtain ⟨l,hl,fl,bl⟩ := I.switch hf e true
  obtain ⟨r,hr,fr,br⟩ := I.switch hf e false
  have dis (g j : G) : Disjoint (tsupport (l g).val) (tsupport (r j).val) :=
    Set.disjoint_of_subset (closed_side fl g) (closed_side fr j) (ray_disjoint 0)
  refine ⟨l,r,hl,hr,dis,switch_null hl,switch_null hr,⟨l,r,hl,hr,?_,rfl⟩,?_⟩
  · rintro g t ⟨h,h'⟩
    exact Set.disjoint_left.mp (dis g g) (subset_tsupport _ (ne_of_gt h))
      (subset_tsupport _ (ne_of_gt h'))
  · convert bl.add br using 1
    ring

/-- Vol. I int:rrallow for arbitrary smooth representatives of rate a.
The proof never uses the second assertion int:packet-small. -/
theorem rrallow (H : VolumeI D) (ha : 0 < a) (ha' : a < 1/2) :
    ∃ k c, 0 < c ∧ ∀ (x : Signed G) (f : Test G), Decay a f →
      packet D f = D.fourier x → ∃ y, Allowance D x y ∧ cheap y (c * paperSize a k f) := by
  obtain ⟨k,C,I⟩ := H a 1 (3/2) ha ha' (by norm_num) (by norm_num)
  refine ⟨k,4 * liftCost C + 1,by linarith [cost_nn C],?_⟩
  intro x f hf e
  obtain ⟨l,r,_,_,_,_,_,w,h⟩ := I.four hf e
  have q := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
    4 * liftCost C ≤ 4 * liftCost C + 1) (hf.paper_nonneg k)
  exact ⟨l+r,w,h.1.trans q,h.2.trans q⟩

theorem available (H : VolumeI D) (x : Signed G) : ∃ y, Allowance D x y := by
  obtain ⟨_,_,_,p⟩ := rrallow H (a:=1/4) (by norm_num) (by norm_num)
  obtain ⟨y,h,_⟩ := p x _ (input_decay x) (packet_balanced D x)
  exact ⟨y,h⟩

end Quantitative
