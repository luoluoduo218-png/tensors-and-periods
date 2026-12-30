import Pad.Padding
import Pad.Switch
import Slots.Width

/-! Follow each of the two endpoint charges through the old consumer.
At the closing pair the orientations reverse. A chord is charged only
at axis 0 and at its own other endpoint. -/
set_option autoImplicit false
noncomputable section
open Finset SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] [Fintype G] {D : Spectrum G Ω} {n k : ℕ}
    {C : ℕ → ℝ} {L : Level G} {M a : ℝ}

def axisCost (r : Edge n → ℝ) (s : Fin n → ℝ) (i : Edge n) :=
  r i + r (prev n i) + ∑ j : Fin n, if i.val = 0 ∨ i.val = j.val + 2 then s j else 0

theorem incident_bound {r : Edge n → ℝ} {s : Fin n → ℝ}
    {u : Edge n → Signed G} {v : Fin n → Signed G}
    (h : ∀ i, cheap (u i) (r i)) (g : ∀ j, cheap (v j) (s j)) (i : Edge n) :
    |incident u v i| ≤ axisCost r s i := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans
      (add_le_add ((h i).edge i).1 ((h (prev n i)).edge i).2)
  · unfold chordCharge
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    by_cases h₀ : i.val = 0
    · simpa [h₀] using (g j).1
    by_cases h₁ : i.val = j.val + 2
    · simpa [h₀,h₁] using (g j).2
    simp [h₀,h₁]

theorem Fixed.charges (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k)
    (x : Edge n → Signed G) (y : Fin n → Signed G) (i : Edge n) :
    let T := I.padding B hk
    |incident (cost T ∘ x) (cost T ∘ y) i| ≤
      axisCost (fun j => 8 * liftCost C * ‖B.P (x j)‖)
        (fun j => 8 * liftCost C * ‖B.P (y j)‖) i := by
  intro T
  exact incident_bound (fun j => (T.allowance (x j)).choose_spec.2)
    (fun j => (T.allowance (y j)).choose_spec.2) i

theorem Fixed.wide (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k)
    (X : Twist n (Signed G) (L.At M))
    (h : ∀ i, axisCost (fun j => 8 * liftCost C * ‖B.P (X.rim j)‖)
        (fun j => 8 * liftCost C * ‖B.P (X.chord j)‖) i ≤ widthAt L M X i) :
    Wide D L M X := by
  apply wide_of_reserve (I.padding B hk)
  intro i
  rw [reserve,sub_le_iff_le_add]
  exact (le_abs_self _).trans ((I.charges B hk X.rim X.chord i).trans (h i))

theorem Fixed.rim (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k)
    (x : Edge n → Signed G) :
    ∃ y, (∀ i, Allowance D (x i) (y i)) ∧
      ∀ i, ATG.Cycle.Fine.Analytic.charges y i ≤
        16 * liftCost C * ‖ATG.Cycle.packet B.P x‖ :=
  (I.padding B hk).rim x

theorem Fixed.supported (I : Fixed D k C) (B : Control D) (hk : k ≤ B.k)
    (i : Edge n) (x : Signed G) :
    ∃ y, Supported i y ∧ B.P y = B.P x ∧ ‖inc i y‖ ≤ 16 * liftCost C * ‖B.P x‖ :=
  (I.padding B hk).supported i x

/-- A control-free sufficient width, expressed in the paper's norm.
Every edge can use its own balanced representative. -/
theorem Interpolate.width (I : Interpolate (SamePacket D) a 1 (3/2) k C)
    (X : Twist n (Signed G) (L.At M))
    (p : Edge n → Test G) (q : Fin n → Test G)
    (hp : ∀ i, Decay a (p i)) (hq : ∀ j, Decay a (q j))
    (ep : ∀ i, packet D (p i) = D.fourier (X.rim i))
    (eq : ∀ j, packet D (q j) = D.fourier (X.chord j))
    (h : ∀ i, axisCost (fun j => 4 * liftCost C * paperSize a k (p j))
        (fun j => 4 * liftCost C * paperSize a k (q j)) i ≤ widthAt L M X i) :
    Wide D L M X := by
  have pick {f : Test G} {x : Signed G} (hf : Decay a f) (e : packet D f = D.fourier x) :
      ∃ y, Allowance D x y ∧ cheap y (4 * liftCost C * paperSize a k f) := by
    obtain ⟨l,r,_,_,_,_,_,w,m⟩ := I.four hf e
    exact ⟨_,w,m⟩
  choose u au cu using fun i => pick (hp i) (ep i)
  choose v av cv using fun j => pick (hq j) (eq j)
  exact ⟨u,v,au,av,fun i => (le_abs_self _).trans ((incident_bound cu cv i).trans (h i))⟩

end Quantitative
