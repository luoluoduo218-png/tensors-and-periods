import Axis.Source
import Axis.Vertices

/-! The public deletion route. Upgrade nonnegative unary increments
to arbitrary signed increments on the literal unordered-pair graph. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {R : Complexes n (seam G) L} {D : Spectrum G Ω}

variable (D : Spectrum G Ω) (X : Div n L M) (i : Edge n) (P : L.At M → ℝ)

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem width_plus (j : Edge n) :
    width (plus X i P) j = width X j + if j = i then mass L M P else 0 := by
  unfold width widthAt unaryMass
  by_cases e : j = i
  · simp only [plus,e,if_true,mul_add,sum_add_distrib,mass]
    ring
  · simp [plus,e]

theorem match_plus :
    matching D (plus X i P) (univ.erase i) = matching D X (univ.erase i) := by
  unfold matching
  rw [adjusted_eq,adjusted_eq]
  apply Graph.same_values
  intro j hj
  simp [width_plus,(mem_erase.mp hj).1]

theorem match_delta : matching D (plus X i P) univ - matching D X univ =
    mass L M P * matching D X (univ.erase i) := by
  have eq := Graph.difference (price D X) (E:=gamma D X)
    (w:=width X) (v:=width (plus X i P)) (mem_univ i)
    (fun j hj => by simp [width_plus,hj])
  rw [width_plus,if_pos rfl,add_sub_cancel_left] at eq
  unfold matching
  simp only [adjusted_eq]
  exact eq

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem join_split :
    plus X i (fun v => max (P v) 0) =
      plus (plus X i P) i (fun v => max (-(P v)) 0) := by
  refine twist_ext (fun j v => ?_) (fun _ => rfl) (fun _ => rfl)
  by_cases a : j = i
  · simp only [plus,a,if_true]
    rcases le_total 0 (P v) with b | b
    · rw [max_eq_left b,max_eq_right (neg_nonpos.mpr b),add_zero]
    · rw [max_eq_right b,max_eq_left (neg_nonneg.mpr b)]
      ring
  · simp [plus,a]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem split_mass :
    mass L M (fun v => max (P v) 0) - mass L M (fun v => max (-(P v)) 0) = mass L M P := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sub]
  dsimp only
  rcases le_total 0 (P v) with b | b
  · rw [max_eq_left b,max_eq_right (neg_nonpos.mpr b),sub_zero]
  · rw [max_eq_right b,max_eq_left (neg_nonneg.mpr b),zero_sub,neg_neg]

theorem signed (H : DeletionRR R D)
    (g : Graph.forest (Graph.subgraph (gamma D X) (univ.erase i))) :
    atDiv R (plus X i P) - atDiv R X =
      unitLength R * mass L M P * matching D X (univ.erase i) := by
  have a := H X i (fun v => max (P v) 0) (fun _ => le_max_right _ _) g
  have b := H (plus X i P) i (fun v => max (-(P v)) 0) (fun _ => le_max_right _ _) g
  rw [join_split] at a
  rw [match_plus] at b
  rw [← split_mass P]
  linear_combination a - b


end Paper
end RimEuler
