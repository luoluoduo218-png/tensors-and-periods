import Pad.Lift

/-! Fill the existing structure in ATG.Allowance. Only a sufficiently
high order is used. Every Control can be extended to that order. -/
set_option autoImplicit false
noncomputable section
open ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω}
  {k : ℕ} {C : ℕ → ℝ}

def Fixed (D : Spectrum G Ω) (k : ℕ) (C : ℕ → ℝ) :=
  Interpolate (SamePacket D) (1/4) 1 (3/2) k C

theorem VolumeI.fixed (H : VolumeI D) : ∃ k C, Fixed D k C :=
  H _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lift field, with the same constant for every input and both sides. -/
theorem Fixed.field (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k)
    (d : Bool) (a : Signed G) (r : ℝ) (h : Jet B.k a r) :
    ∃ y, Facing d y ∧ D.fourier y = D.fourier a ∧ cheap y (liftCost C * r) := by
  obtain ⟨y,f,e,m⟩ := Interpolate.lift I d (input_decay a)
  have q := mul_le_mul_of_nonneg_left (jet_iff.mp (weaken h hk)) (cost_nn C)
  rw [packet_balanced] at e
  exact ⟨y,f,e,m.1.trans q,m.2.trans q⟩

def Fixed.padding (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k) : Padding B where
  C := liftCost C
  nn := cost_nn C
  lift := I.field B hk

/-- The estimate for B is preserved when its order is increased. -/
def enlarge (B : Control D) (k : ℕ) : Control D where
  k := max k B.k
  C := B.C
  nn := B.nn
  estimate x r h := B.estimate x r (weaken h (le_max_right _ _))

theorem second_gap (H : VolumeI D) :
    ∃ k c, 0 ≤ c ∧ ∀ B : Control D, k ≤ B.k → ∃ T : Padding B, T.C = c := by
  obtain ⟨k,C,I⟩ := H.fixed
  exact ⟨k,liftCost C,cost_nn C,fun B h => ⟨I.padding B h,rfl⟩⟩

theorem extend_any (H : VolumeI D) (B : Control D) :
    ∃ B' : Control D, B.k ≤ B'.k ∧ B'.C = B.C ∧ Nonempty (Padding B') := by
  obtain ⟨k,C,I⟩ := H.fixed
  exact ⟨enlarge B k,le_max_right _ _,rfl,⟨I.padding _ (le_max_left _ _)⟩⟩

end Quantitative
