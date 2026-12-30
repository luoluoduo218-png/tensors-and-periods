import Axis.Uncut

/-! Normalize a unary slot by keeping the entire inactive pole and
its incident seams, and making the other full widths one. All null
auxiliary seams remain in place. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Pin
variable (P : Pin n L M) (X : Div n L M) (D : Spectrum G Ω)

def arms (e : Edge n) := if P.axis ∈ ends e then X.rim e else 0

def star : Div n L M where
  unary i := if i = P.axis then X.unary i else
    (realize L M (fun _ => 1) (P.arms X) X.chord).unary i
  rim := P.arms X
  chord := X.chord

theorem kept : fixed (some P) X (P.star X) := by
  refine ⟨by simp [star],rfl,?_⟩
  intro e he
  simp [star,arms,he]

theorem unit_other (h : ∑ v, L.archWeight v = 1) (j : Edge n) (hj : j ≠ P.axis) :
    width (P.star X) j = 1 := by
  have eq := congrFun (realizes (M:=M) h (n:=n) (fun _ => 1) (P.arms X) X.chord) j
  simpa only [width,widthAt,unaryMass,star,if_neg hj,realize] using eq

theorem at_center (e : Edge n) (he : e ∈ support D (P.star X).rim) :
    P.axis ∈ ends e := by
  by_contra z
  have v := (live D _ e).mp he
  simp [star,arms,z] at v

theorem star_graph : RimEuler.Forest (support D (P.star X).rim) :=
  star_forest P.axis (P.at_center X D)

theorem no_active : induced (univ.erase P.axis) (support D (P.star X).rim) = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro e he
  have h := induced_erase.mp he
  rw [induced_all] at h
  exact h.2 (P.at_center X D _ h.1)

theorem active_value (h : ∑ v, L.archWeight v = 1) :
    value D (P.star X) (active (some P)) = 1 := by
  rw [value,active,empty_graph (no_active P X D)]
  exact prod_eq_one fun j hj => P.unit_other X h j (mem_erase.mp hj).1

end Pin

/-- The matching part of a unary cut evaluated on the SAME full
widths, at the top of the slot. No forest hypothesis is used here. -/
theorem cut_polynomial (D : Spectrum G Ω) (P : Pin n L M) (X : Div n L M) :
    value D X univ - value D (P.lower X) univ =
    P.mass * value D X (active (some P)) := by
  unfold value
  rw [Pin.same_rim]
  have q := poly_change (energy D X.rim) (support D X.rim)
    (w':=width (P.lower X)) (w:=width X) (mem_univ P.axis) (P.apart X)
  rw [active,← P.mass_diff X]
  linear_combination -q


end RimEuler
