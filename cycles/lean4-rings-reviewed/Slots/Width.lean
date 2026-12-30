import Slots.FourMaps
import ATG.Euler

/-! Vol. I 5625–5628, 5653–5664 and 5744–5760.
All actual twists have a width contribution from the auxiliary
chords as well as from the rim. Use the same allowance definition
for both and take U equal to all axes. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic

namespace SlotBridge
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G} {R : Complexes n (seam G) L} {B : Control D} {M : ℝ}

/-- Chord j goes from zero to j+2. No auxiliary chord is on the
closing pair, whose two masses have already been counted in charges. -/
def chordCharge (y : Fin n → Signed G) (i : Edge n) : ℝ :=
  ∑ j, ((if i.val = 0 then (seam G).μ (y j) else 0) +
         (if i.val = j.val + 2 then (seam G).ν (y j) else 0))

def incident (x : Edge n → Signed G) (y : Fin n → Signed G) (i : Edge n) : ℝ :=
  charges x i + chordCharge y i

def widthAt (L : Level G) (M : ℝ) (X : Twist n (Signed G) (L.At M)) (i : Edge n) : ℝ :=
  unaryMass (L.places M).β X i + incident X.rim X.chord i

theorem incident_zero (x : Edge n → Signed G) (i : Edge n) :
    incident x 0 i = charges x i := by
  simp [incident,chordCharge]

theorem rim_width (X : Twist n (Signed G) (L.At M)) (hc : X.chord = 0) (i : Edge n) :
    widthAt L M X i = fullWidth L M X i := by
  rw [widthAt,hc,incident_zero]
  unfold fullWidth widths charges prev
  rw [add_assoc]

def Wide (D : Spectrum G Ω) (L : Level G) (M : ℝ) (X : Twist n (Signed G) (L.At M)) : Prop :=
  ∃ (u : Edge n → Signed G) (v : Fin n → Signed G),
    (∀ i, Allowance D (X.rim i) (u i)) ∧ (∀ j, Allowance D (X.chord j) (v j)) ∧
    ∀ i, incident u v i ≤ widthAt L M X i

def Inertia (R : Complexes n (seam G) L) (D : Spectrum G Ω) : Prop :=
  ∀ (M : ℝ) (X : Twist n (Signed G) (L.At M)), Wide D L M X →
    ∀ j : ℤ, 0 < j → IsZero ((H R.Big j).obj (R.R (L.atBand M X)))

/-- Pick one allowance independently at every seam. This depends
only on seam profiles, not on the chosen unary widths or a guard law. -/
def cost (T : Padding B) (x : Signed G) := (T.allowance x).choose

def reserve (T : Padding B) (x : Edge n → Signed G) (y : Fin n → Signed G) (i : Edge n) :=
  incident (cost T ∘ x) (cost T ∘ y) i - incident x y i

theorem wide_of_reserve (T : Padding B) (X : Twist n (Signed G) (L.At M))
    (hw : ∀ i, reserve T X.rim X.chord i ≤ unaryMass (L.places M).β X i) :
    Wide D L M X := by
  refine ⟨cost T ∘ X.rim, cost T ∘ X.chord, fun i => (T.allowance (X.rim i)).choose_spec.1,
    fun j => (T.allowance (X.chord j)).choose_spec.1, fun i => ?_⟩
  exact sub_le_iff_le_add.mp (hw i)

theorem upper_of_reserve (T : Padding B) (w : Inertia R D)
    (Q : Board n (seam G) (L.At M))
    (hw : ∀ U i, reserve T (Q.corner U).rim (Q.corner U).chord i ≤
        unaryMass (L.places M).β (Q.corner U) i) :
    (Q.chain R).Upper :=
  fun U => w M (Q.corner U) (wide_of_reserve (L:=L) (M:=M) T _ (hw U))

theorem zero_allowance (D : Spectrum G Ω) : Allowance D 0 0 := by
  have z : Effective (0 : Signed G) := fun _ _ => le_rfl
  have sw : Switch D 0 0 := ⟨0,0,z,z,rfl,by rw [map_zero, neg_zero], (zero_add _).symm⟩
  exact ⟨0,0,sw,sw,fun _ _ h => (lt_irrefl (0:ℝ)) h.1,(zero_add _).symm⟩

theorem rim_wide (X : Twist n (Signed G) (L.At M)) (hc : X.chord = 0)
    (y : Edge n → Signed G) (hy : ∀ i, Allowance D (X.rim i) (y i))
    (hw : ∀ i, charges y i ≤ fullWidth L M X i) :
    Wide D L M X := by
  refine ⟨y,0,hy,?_,?_⟩
  · intro j
    rw [hc]
    exact zero_allowance D
  · intro i
    rw [incident_zero,rim_width X hc]
    exact hw i

end SlotBridge
