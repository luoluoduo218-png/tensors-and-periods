import Axis.CellGraph

/-! One arbitrary pole increment with all profiles fixed. The matching
derivative depends on the original adjusted widths outside the deleted axis. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (X : Divisor n L) (i : Edge n) (P Q : Pole L)

def increase : Divisor n L :=
  ⟨fun j => X.pole j + if j = i then P else 0,X.profile⟩

omit [Fintype G] in
theorem increase_eq (Y : Divisor n L) (e : X.profile = Y.profile)
    (h : ∀ j, j ≠ i → X.pole j = Y.pole j) :
    increase X i (Y.pole i - X.pole i) = Y := by
  refine Divisor.ext ?_ e
  funext j
  by_cases t : j = i
  · simp only [increase,t,if_true]; abel
  · simp [increase,t,h j t]

omit [Fintype G] in
theorem twice : increase (increase X i P) i Q = increase X i (P+Q) := by
  refine Divisor.ext ?_ rfl
  funext j
  by_cases t : j = i <;> simp [increase,t,add_assoc]

theorem positive (e : Effective P) : LEq X (increase X i P) := by
  refine ⟨?_,fun _ _ _ => le_rfl⟩
  intro j t
  by_cases g : j = i
  · simpa [increase,g] using e t
  · simp [increase,g]

omit [Fintype G] in
theorem one : Single X (increase X i P) := by
  refine .inl ⟨rfl,i,?_⟩
  intro j ne
  simp [increase,ne]

theorem from_increase (x : Div n L M) (b : Outside n G) (p : L.At M → ℝ) :
    increase (embedTable x b) i (fromTable L M p) = embedTable (Paper.plus x i p) b := by
  classical
  refine Divisor.ext ?_ rfl
  funext j
  change fromTable L M (x.unary j) + _ = fromTable L M ((Paper.plus x i p).unary j)
  apply Subtype.ext
  funext t
  rcases t with v|a
  · by_cases hv : ∃ w, L.place M w = v
    · obtain ⟨w,rfl⟩ := hv
      by_cases hj : j = i <;>
        simp [fromTable,(L.distinct M).extend_apply,Paper.plus,hj]
    by_cases hj : j = i <;> simp [fromTable,hj,Function.extend,hv]
  · by_cases hj : j = i <;> simp [fromTable,hj]

variable [MeasurableSpace G] (D : Spectrum G Ω)

theorem width_step (j : Edge n) :
    widthsOf (increase X i P) j = widthsOf X j + if j = i then mass P else 0 := by
  by_cases t : j = i <;> simp [widthsOf,increase,t,mass_add,add_right_comm]

theorem erased :
    poly (increase X i P) D (univ.erase i) = poly X D (univ.erase i) := by
  apply Graph.same_values
  intro j h
  simp [width_step,(mem_erase.mp h).1]

theorem derivative :
    poly (increase X i P) D univ - poly X D univ = mass P * poly X D (univ.erase i) := by
  have e := Graph.difference (energy X D) (E:=graph X D)
    (v:=widthsOf (increase X i P)) (w:=widthsOf X) (mem_univ i)
    (fun j h => by simp [width_step,h])
  rw [width_step,if_pos rfl,add_sub_cancel_left] at e
  exact e

end RimEuler.Cells
