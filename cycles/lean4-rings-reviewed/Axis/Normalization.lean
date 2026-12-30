import Axis.Transport
import Axis.Public

/-! The shifted unit rectangle may have nonzero original seams.
Recover the old normalization by the empty packet graph. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {R : Complexes n (seam G) L} {D : Spectrum G Ω}

def Sources (R : Complexes n (seam G) L) (D : Spectrum G Ω) : Prop :=
  ActiveForests R D ∨ (ForestRR R D ∧ DeletionRR R D)

theorem obtain_data (s : Sources R D) (h : ∑ v, L.archWeight v = 1)
    (w : Inertia R D) : Quantitative.EulerData R D (unitLength R) := by
  rcases s with a|⟨b,d⟩
  · exact from_active a h w
  · exact from_print b d h

theorem read_forest (s : Sources R D) (h : ∑ v, L.archWeight v = 1)
    (w : Inertia R D) (X : Div n L M) (c : Clean D X)
    (g : RimEuler.Forest (support D X.rim)) :
    atDiv R X = unitLength R * value D X univ := by
  rcases s with a|⟨b,_⟩
  · exact uncut (active_source a) h w X c g
  · rw [← match_eq D X c]
    apply b
    rw [gamma_eq D X c,Graph.as_pairs]
    exact g

end Paper

namespace Background
open Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
  {D : Spectrum G Ω} (b : Fin n → Signed G) (hb : Null D b)
  (h : ∑ v, L.archWeight v = 1) (Q : Raw n (seam G) L)
  (w : Inertia Q.diagram D) (s : Sources Q.diagram D)

include hb h w s

theorem normalization : unitLength (pull b Q).diagram = unitLength Q.diagram := by
  let B := rectangle n L 0
  have a := rectangle_length (pull b Q).diagram D (M:=0) h (inertia b Q hb h w)
  change atDiv (pull b Q).diagram B = unitLength (pull b Q).diagram at a
  rw [at_pull] at a
  have c : Clean D (put b B) := by
    intro j
    rw [keep_packet b hb]
    exact clean_zero D (X:=B) rfl j
  have g : RimEuler.Forest (support D (put b B).rim) := by
    refine forest_of_miss (i:=0) ?_
    simp [live,put,Rebase.put,B,rectangle,realize]
  have q := read_forest s h w (put b B) c g
  have t : value D (put b B) univ = value D B univ := by
    unfold value
    rw [keep_width b h]
    rfl
  rw [t,show value D B univ = 1 from rectangle_value D h,mul_one] at q
  exact a.symm.trans q

theorem transfer : Sources (pull b Q).diagram D := by
  have p := normalization b hb h Q w s
  rcases s with a|⟨g,d⟩
  · exact Or.inl (move_active b hb h Q a)
  · exact Or.inr ⟨move_forest b hb h Q p g,move_deletion b hb h Q p d⟩

theorem transported : Quantitative.EulerData (pull b Q).diagram D (unitLength Q.diagram) := by
  rw [← normalization b hb h Q w s]
  exact obtain_data (transfer b hb h Q w s) h (inertia b Q hb h w)


end Background
end RimEuler
