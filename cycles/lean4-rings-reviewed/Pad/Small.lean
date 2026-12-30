import Pad.Bracket
import Pad.Variation

/-! Direct quantitative squeeze, without passing through the cycle
identity or a continuity theorem for already identified corrections. -/
set_option autoImplicit false
noncomputable section
open Finset SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n : ℕ}
    {r s δ : ℝ} {L : Level G} {R : Complexes n (seam G) L}
    {x : Edge n → Signed G} {i : Edge n}

theorem EulerData.shift (e : EulerData R D s) (x : Edge n → Signed G) (w v : Edge n → ℝ) :
    χ R w x - s * intrinsic D w x = χ R v x - s * intrinsic D v x := by
  let g (u : Edge n → ℝ) := χ R u x - s * intrinsic D u x
  let set (J : Finset (Edge n)) (i : Edge n) := if i ∈ J then w i else v i
  have t (J) : g (set J) = g v := by
    induction J using Finset.induction_on with
    | empty => simp [set]
    | @insert j J hj ih =>
      have ht : set (insert j J) = Function.update (set J) j (w j) := by
        funext k
        by_cases h : k = j
        · subst k
          simp [set]
        simp [set,h]
      rw [ht,← ih]
      unfold g
      linarith only [e.unary (set J) x j (w j)]
  simpa only [set,mem_univ,if_true] using t univ

theorem squeeze_bound (e : EulerData R D s) (h : Inertia R D)
    (norm : ∑ a, L.archWeight a = 1)
    (p : ∀ j, Paid D (x j) r) (m : ∀ j, packetNorm D (x j) ≤ r)
    (hδ : 0 ≤ δ) (le : δ ≤ r) (q : Paid D (x i) δ) (a : packetNorm D (x i) ≤ δ)
    (w : Edge n → ℝ) :
    |χ R w x - s * intrinsic D w x| ≤ |s| * variation n r * δ := by
  rw [e.shift x w (flat n r)]
  obtain ⟨y,z,u,v,hy,hz,hu,hv,lower,upper⟩ := bracket e h norm p hδ le q
  have aux {b : Edge n → ℝ} {t : Signed G} (hb : Around r δ b) (ht : D.fourier t = 0) :
      |s * intrinsic D (flat n r) x - s * intrinsic D b (Function.update x i t)| ≤
        |s| * variation n r * δ := by
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (nearby hδ le m a hb ht) (abs_nonneg _)
  have left := (abs_sub_le_iff.mp (aux hu hy)).1
  have right := (abs_sub_le_iff.mp (aux hv hz)).2
  exact abs_sub_le_iff.mpr ⟨by linarith only [right,upper],by linarith only [left,lower]⟩

end Quantitative
