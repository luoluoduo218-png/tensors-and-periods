import Pad.Padding
import ATG.Counting

/-! Negative control, not imported by Pad.Entry.
A fake central node in the trivial type admits counting estimates and
controls at every positive order, but rules out every Padding. -/
set_option autoImplicit false
noncomputable section
open Real Finset MeasureTheory ATG ATG.Cycle.Fine.Analytic
namespace Quantitative.Obstruction

def trivial : Unit →* Spectral.Mat 1 where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul _).symm

def node (u : ℝ) : Spectrum Unit Unit where
  dim _ := 1
  freq _ := u
  rep _ := trivial
  adj _ _ := Matrix.conjTranspose_one.symm

def count (u : ℝ) : Count (node u) where
  H := 1
  W := 1
  hn := zero_le_one
  wn := zero_le_one
  dim _ := by simp [node]
  windows v s _ := by
    apply (sum_le_univ_sum_of_nonneg (fun z => Nat.cast_nonneg ((node u).dim z))).trans
    simpa [Fintype.sum_unique,node] using
      Real.log_nonneg (show 1 ≤ 2 + |v| by linarith [abs_nonneg v])

theorem pulse_compact : HasCompactSupport bump := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro x hx
  exact bump_off (le_of_not_gt (fun h => hx (abs_le.mp h.le)))

def pulse : Signed Unit := fun _ => ⟨bump,rapidCompact bump_smooth pulse_compact⟩

theorem pulse_pos : 0 < ∫ t, balancedTest pulse () t := by
  have h : HasCompactSupport (balancedTest pulse ()) := pulse_compact.mul_left
  apply integral_pos_of_integrable_nonneg_nonzero
    (balanced bump_smooth).continuous ((balanced bump_smooth).continuous.integrable_of_hasCompactSupport h)
    (x:=0)
  · exact fun x => mul_nonneg (exp_pos _).le (mul_nonneg
      (smoothTransition.nonneg _) (smoothTransition.nonneg _))
  · norm_num [balance,bump,smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]

theorem centre (x : Signed Unit) :
    ((node 0).fourier x () (0 : Fin 1) (0 : Fin 1)).re = ∫ t, balancedTest x () t := by
  rw [← packet_balanced]
  simp [packet,transform,mode,node,trivial,Fintype.sum_unique,integral_complex_ofReal]

theorem impossible (B : Control (node 0)) : ¬ Nonempty (Padding B) := by
  rintro ⟨T⟩
  obtain ⟨r,hr⟩ := bounds (-pulse) B.k
  obtain ⟨p,h,e,_⟩ := T.lift true _ r hr
  have hn : 0 ≤ ∫ t, balancedTest p () t :=
    integral_nonneg (fun t => mul_nonneg (exp_pos _).le (h.1 () t))
  rw [← centre,e,map_neg,Pi.neg_apply,Matrix.neg_apply,Complex.neg_re,centre] at hn
  exact not_le_of_gt (neg_lt_zero.mpr pulse_pos) hn

theorem counterexample :
    (∀ j : ℕ, 1 ≤ j → ∃ B : Control (node 0), B.k = j) ∧
    (∀ B : Control (node 0), ¬ Nonempty (Padding B)) ∧ ¬ VolumeI (node 0) := by
  refine ⟨fun j hj => ⟨(count 0).control j hj,rfl⟩,impossible,?_⟩
  intro h
  obtain ⟨B,_,_,p⟩ := extend_any h ((count 0).control 1 le_rfl)
  exact impossible B p

end Quantitative.Obstruction
