import Axis.Spokes

/-! Recover the ordinary scale from one uncut rectangle in the
actual complex. Vanishing only on this rectangle suffices. Neither
positivity of its length nor general inertia is needed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


def UnitSections (S : System n L) : Prop :=
  ∀ j : ℤ, 0 < j → IsZero ((H S.Big j).obj (S.R 0 (L.atBand 0 (rectangle n L 0))))

theorem unit_higher {D : Spectrum G Ω} {S : System n L} (h : ∑ v, L.archWeight v = 1)
    (w : WideRule S D) : UnitSections S := by
  refine w (rectangle n L 0) 0 0 0 0 (fun _ => zero_allowance D)
    (fun _ => zero_allowance D) (fun _ => zero_allowance D) ?_
  intro i
  rw [full,rectangle_width h,incident_zero]
  simp [charges]

theorem unit_value {S : System n L} (u : UnitSections S) (m : ℝ) :
    atAll S (rectangle n L m) 0 = normalization S := by
  unfold atAll atDiv rectangle
  rw [band_eq]
  exact (restrict S 0).diagram.of_wide _ fun j hj _ => u j (by omega)

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (h : ∑ v, L.archWeight v = 1)

include h in
theorem forest_from_active (u : UnitSections S) (a : ActiveForests S D) : ForestRR S D := by
  intro m X b g
  let B := rectangle n L m
  obtain ⟨r,t⟩ := a none B 0
  have calibrate (Y : Div n L m) (c : Outside n G) (f : Graph.forest (gamma D Y c)) :
      atAll S Y c = r * matching D Y c univ := by
    obtain ⟨d,v⟩ := t Y c (by simp [same,active])
      (by simpa [active,Graph.subgraph] using f)
    exact (none_value (restrict S c).diagram d).symm.trans v
  have fg : Graph.forest (gamma D B 0) := by
    rw [graph_restrict D B 0 (silent_zero D),Paper.gamma_eq D _ (clean_zero _ rfl),Graph.as_pairs]
    refine forest_of_miss (i:=0) ?_
    simp [live,B,rectangle,realize]
  have eq := calibrate B 0 fg
  have one' : matching D B 0 univ = 1 := by
    rw [← put_zero B,actual_matching 0 (silent_zero D) h,
      Paper.match_eq _ _ (clean_zero _ rfl)]
    exact rectangle_value D h
  rw [one',mul_one,unit_value u] at eq
  rw [eq]
  exact calibrate X b g

end AllPairs
end RimEuler
