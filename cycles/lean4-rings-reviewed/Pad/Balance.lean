import Pad.Seminorm
import Pad.Room
import ATG.Jet

/-! Pass between the paper's real functions and the signed thicknesses.
The rate 1/4 applies to the balanced input, while the recovered seam
comes from a rate strictly larger than 1/2. -/
set_option autoImplicit false
noncomputable section
open Real ATG.Cycle.Fine.Analytic
open scoped ContDiff
namespace Quantitative

variable {G : Type} {a : Signed G} {k j : ℕ} {r b : ℝ} {p : Test G}

def balancedTest (a : Signed G) : Test G := fun g => balance (a g).val

theorem weaken (h : Jet k a r) (hj : j ≤ k) : Jet j a r :=
  ⟨h.1,fun g n hn => h.2 g n (hn.trans hj)⟩

/-- Uniformity in the finite set of labels follows directly from Rapid.
This route does not call the Jet or quotient-norm estimates. -/
theorem signed_decay [Finite G] (a : Signed G) {η : ℝ} (hη : 0 < η) (hle : η ≤ 1/2) :
    Decay η (balancedTest a) := by
  refine ⟨hη,fun g => balanced (smooth a g),(finite_iff ..).mpr ?_⟩
  intro j
  have each (g : G) : ∃ M : ℝ, ∀ x, sample η (balancedTest a) j g x ≤ M := by
    obtain ⟨_,d,hd,h⟩ := (show Rapid (a g).val from (a g).property)
    obtain ⟨m,hm,w⟩ := h j
    refine ⟨m,fun x => sample_le.mpr ((w x).trans ?_)⟩
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hle.trans hd.le))
        (abs_nonneg _))) hm
  choose M hM using each
  obtain ⟨m,hm⟩ := Finite.bddAbove_range M
  refine ⟨m,?_⟩
  rintro _ ⟨g,x,rfl⟩
  exact (hM g x).trans (hm (Set.mem_range_self g))

theorem input_decay [Fintype G] (a : Signed G) : Decay (1/4) (balancedTest a) :=
  signed_decay a (by norm_num) (by norm_num)

theorem jet_iff [Fintype G] [Nonempty G] :
    Jet k a r ↔ paperSize (1/4) k (balancedTest a) ≤ r := by
  have d := input_decay a
  rw [← d.size_eq]
  constructor
  · exact fun h => size_le (fun n hn g => h.2 g n hn)
  · intro e
    exact ⟨(d.nonneg _).trans e,fun g _ hj x => (d.point hj g x).trans
      (mul_le_mul_of_nonneg_right e (exp_pos _).le)⟩

def undo (p : Test G) (g : G) (t : ℝ) := exp (-(t/2)) * p g t

@[simp] theorem undo_balance (p : Test G) (g : G) : balance (undo p g) = p g := by
  funext t
  rw [balance,undo,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem undo_input (a : Signed G) (g : G) : undo (balancedTest a) g = (a g).val := by
  funext t
  unfold undo balancedTest balance
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem Decay.rapid (h : Decay b p) (hb : 1/2 < b) (g : G) : Rapid (undo p g) := by
  refine ⟨((contDiff_id.div_const (2:ℝ)).neg.exp).mul (h.smooth g),b,hb,fun n => ?_⟩
  letI : Nonempty G := ⟨g⟩
  rw [undo_balance]
  exact ⟨size b n p,h.nonneg n,h.point le_rfl g⟩

def seamOf (p : Test G) (h : Decay b p) (hb : 1/2 < b) : Signed G :=
  fun g => ⟨undo p g,h.rapid hb g⟩

@[simp] theorem seamOf_balanced (h : Decay b p) (hb : 1/2 < b) :
    balancedTest (seamOf p h hb) = p := funext (undo_balance p)

theorem seamOf_value (h : Decay b p) (hb : 1/2 < b) (g : G) (x : ℝ) :
    (seamOf p h hb g).val x = exp (-(x/2)) * p g x := rfl

theorem positive_iff (h : Decay b p) (hb : 1/2 < b) (g : G) (x : ℝ) :
    0 < (seamOf p h hb g).val x ↔ 0 < p g x := by
  rw [seamOf_value,mul_pos_iff_of_pos_left (exp_pos _)]

theorem same_support (h : Decay b p) (hb : 1/2 < b) (g : G) :
    tsupport (seamOf p h hb g).val = tsupport (p g) := by
  unfold tsupport
  apply congrArg (fun s : Set ℝ => closure s)
  apply Set.ext
  intro x
  rw [Function.mem_support,Function.mem_support,seamOf_value,mul_ne_zero_iff]
  simp [exp_ne_zero]

end Quantitative
