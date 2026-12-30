import Axis.Star

/-! The scale of the actual cone is recovered by comparing the
two star corners. It is never an input to the forest rule. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable {R : Complexes n (seam G) L} {D : Spectrum G Ω}
    (H : ActiveRR R D) (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D)
    (P : Pin n L M) (X : Div n L M)

include H h inert

theorem star_difference (c : Clean D X) :
    atDiv R (P.star X) - atDiv R (P.lower (P.star X)) = scale R * P.mass := by
  have top : Clean D (P.star X) := c
  have low : Clean D (P.lower (P.star X)) := by
    intro j
    rw [Pin.same_chord]
    exact top j
  have f := P.star_graph X D
  have g : RimEuler.Forest (support D (P.lower (P.star X)).rim) := by
    rw [Pin.same_rim]
    exact f
  rw [uncut H h inert _ top f, uncut H h inert _ low g,← mul_sub,cut_polynomial,
    P.active_value X D h,mul_one]

/-- First compute the Euler length of the actual one-pin complex.
The expression has no full matching polynomial or cycle trace. -/
theorem slot_price (c : Clean D X) :
    ∃ a : FiniteH R.embed (P.slot X R),
      euler R.len (n+4) a = scale R * P.mass * value D X (active (some P)) := by
  obtain ⟨b,t⟩ := H (some P) X c
  obtain ⟨a,ha⟩ := t (P.star X) (P.kept X) c
    (deleted_forest _ _ _)
  rw [some_value,star_difference H h inert P X c,P.active_value X D h,mul_one] at ha
  obtain ⟨d,hd⟩ := t X (fixed_self _ _) c (deleted_forest _ _ _)
  exact ⟨d,by rw [ha]; exact hd⟩

theorem cut_difference (c : Clean D X) :
    atDiv R X - atDiv R (P.lower X) = scale R * P.mass * value D X (active (some P)) := by
  obtain ⟨a,t⟩ := slot_price H h inert P X c
  exact (pin_difference R P X a).symm.trans t

def residual (R : Complexes n (seam G) L) (D : Spectrum G Ω) (X : Div n L M) :=
  atDiv R X - scale R * value D X univ

theorem subtract_pin (c : Clean D X) :
    residual R D (P.lower X) = residual R D X := by
  have y := cut_difference H h inert P X c
  rw [mul_assoc,← cut_polynomial] at y
  unfold residual
  linarith


end RimEuler
