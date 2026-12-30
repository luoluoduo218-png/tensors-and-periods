import Pad.Norm

/-! 第一卷 def:room、Artin (6.2)。中心 T 的左右半线在端点处
各留一个单位的空隙。对全部 L ≥ 1 精确求出共同常数的阈值。 -/
set_option autoImplicit false
noncomputable section
open Set
namespace Quantitative

structure Room (C T : ℝ) (E : Set ℝ) : Prop where
  closed : IsClosed E
  scale : 1 ≤ C
  intervals : ∀ L : ℝ, 1 ≤ L → ∃ u, Icc (u-L/2) (u+L/2) ⊆ E ∧ |u-T| ≤ C*L

def ray (d : Bool) (T : ℝ) := if d then Iic (T-1) else Ici (T+1)

theorem room_iff (d : Bool) (T C : ℝ) : Room C T (ray d T) ↔ 3/2 ≤ C := by
  constructor
  · intro r
    obtain ⟨u,sub,b⟩ := r.intervals 1 le_rfl
    rw [mul_one,abs_le] at b
    cases d
    · have h : T+1 ≤ u-1/2 := sub (left_mem_Icc.mpr (by linarith))
      linarith
    · have h : u+1/2 ≤ T-1 := sub (right_mem_Icc.mpr (by linarith))
      linarith
  · intro h
    refine ⟨by cases d <;> simp [ray,isClosed_Iic,isClosed_Ici],by linarith,?_⟩
    intro L hL
    have reach := mul_le_mul_of_nonneg_right h (show 0 ≤ L by linarith)
    cases d
    · refine ⟨T+1+L/2,?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
      intro t ht
      change T+1 ≤ t
      linarith [ht.1]
    · refine ⟨T-1-L/2,?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
      intro t ht
      change t ≤ T-1
      linarith [ht.2]

theorem room (d : Bool) (T : ℝ) : Room (3/2) T (ray d T) := (room_iff ..).mpr le_rfl

theorem unit_fails (d : Bool) (T : ℝ) : ¬ Room 1 T (ray d T) := by
  rw [room_iff]
  norm_num

theorem ray_disjoint (T : ℝ) : Disjoint (ray true T) (ray false T) := by
  exact Set.disjoint_left.mpr fun x (a : x ≤ T-1) (b : T+1 ≤ x) => by linarith

theorem ray_center (d : Bool) {x : ℝ} (h : x ∈ ray d 0) : if d then x ≤ -1 else 1 ≤ x := by
  cases d <;> simpa [ray] using h

end Quantitative
