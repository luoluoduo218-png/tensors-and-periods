import Axis.Band

/-! The uncut normalization and the missing-edge base case. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable {R : Complexes n (seam G) L} {D : Spectrum G Ω}

theorem uncut (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)
    (X : Div n L M) (c : Clean D X) (f : RimEuler.Forest (support D X.rim)) :
    atDiv R X = scale R * value D X univ := by
  let B := rectangle n L M
  have clean : Clean D B := clean_zero D rfl
  have empty : support D B.rim = ∅ := by
    ext e
    simp [live,B,rectangle,realize]
  obtain ⟨b,t⟩ := H none B clean
  obtain ⟨d,eq⟩ := t B trivial clean (by
    rw [active,induced_all,empty]
    exact forest_of_miss (i:=0) (by simp))
  rw [none_value,active,show atDiv R B = scale R from rectangle_length R D h inert,
    show value D B univ = 1 from rectangle_value D h,mul_one] at eq
  obtain ⟨a,y⟩ := t X trivial c (by rw [active,induced_all]; exact f)
  rw [eq,← none_value R a]
  exact y

theorem missing (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)
    (X : Div n L M) (c : Clean D X) (i : Edge n) (z : D.fourier (X.rim i) = 0) :
    atDiv R X = scale R * Quantitative.intrinsic D (width X) X.rim := by
  rw [← value_all]
  exact uncut H h inert X c (forest_of_miss (i:=i) fun hi => (live _ _ _).mp hi z)

/-- The exact forest field of the old EulerData. No hypothesis
requiring a seam to vanish as a thickness, or its masses to vanish. -/
theorem normal_forest (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)
    (w : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n) (z : D.fourier (x i) = 0) :
    χ R w x = scale R * Quantitative.intrinsic D w x := by
  have t := missing H h inert (realize L 0 w x 0) (clean_zero D rfl) i z
  rw [to_normal,realizes h] at t
  exact t


end RimEuler
