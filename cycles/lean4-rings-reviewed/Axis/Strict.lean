import Axis.Playground

/-! The freedom examples cannot be mistaken for full frames:
even the positive rectangle with all widths two violates wide inertia. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

open AllPairs.Diagnostic

def twice (n : ℕ) (L : Level G) := RimEuler.realize L 0 (n:=n) (fun _ => 2) 0 0

theorem zero_section (r : ℝ) : size.val ((H Gr 0).obj (model r)) = 1 := by
  rw [size.iso (read r 0),measured,if_pos rfl]

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω)
   (r : ℝ) (h : ∑ v, L.archWeight v = 1)
include h

theorem twice_value (n : ℕ) :
    atAll (family D r n L) (twice n L) 0 = 2^(n+3) := by
  have z : gamma D (twice n L) 0 = ∅ := by
    rw [graph_restrict D _ 0 (silent_zero _),Paper.gamma_eq D _ (clean_zero _ rfl)]
    have k : RimEuler.support D (twice n L).rim = ∅ := by
      ext i; simp [live,twice,RimEuler.realize]
    rw [k,image_empty]
  have g : Graph.forest (gamma D (twice n L) 0) := by
    rw [z]; exact ⟨by simp [Graph.simple],by simp⟩
  have w : adjusted (twice n L) 0 = fun _ => 2 := by
    rw [widths_eq]; funext i; rw [full,no_fee,add_zero,twice,realizes h]
  rw [evaluate,agrees _ _ _ _ _ g,matching,z,
    Graph.no_edges (by simp [Graph.subgraph]),w]
  simp [Edge]

theorem fails_wide (n : ℕ) : ¬WideRule (family D r n L) D := by
  intro bad
  let Q := (restrict (family D r n L) 0).diagram
  let X := twice n L
  have u : ∀ j : ℤ, 0 < j → IsZero ((H Q.Big j).obj (Q.R (L.atBand 0 X))) := by
    refine bad X 0 0 0 0 (fun _ => zero_allowance D) (fun _ => zero_allowance D)
      (fun _ => zero_allowance D) (fun i => ?_)
    unfold X
    rw [full,no_fee,add_zero,incident_zero,twice,realizes h]
    simp [charges]
  have a : atAll (family D r n L) X 0 = 1 := by
    have b : Q.len.val (Q.H (L.atBand 0 X) 0) = 1 := by
      have t : Q.H (L.atBand 0 X) 0 ≅ (H Gr 0).obj
          (model (score D r (0,L.atBand 0 X))) := Q.compare _ _
      exact (size.iso t).trans (zero_section _)
    exact (Q.of_wide (L.atBand 0 X) fun j hj _ => u j (by omega)).trans b
  have big : (1:ℝ) < 2^(n+3) := one_lt_pow₀ (by norm_num) (by omega)
  exact big.ne ((twice_value D r h n).symm.trans a).symm

end RimEuler.Graded
