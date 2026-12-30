import Slots.GuardGeometry
import ATG.Cohomology

/-! Vol. I, local cost (finite places). Start with the untruncated
integer orbit. Tests have two possible orders, a cap at the self
term, and a ramification contribution at coincident times. -/
set_option autoImplicit false
noncomputable section
open Finset Real ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Orbit
open scoped Classical

variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
    (v : PrimeChart G)

abbrev Label := ℤ × v.inertia
def base : Label v := (0,1)

def dt (q : ℕ) (j : Label v) : ℝ := (j.1 : ℝ) * log q
def colour (j : Label v) : G := v.coset j.1 j.2

def weight (q : ℕ) (A : Seam S G) (a : S) (x : ℝ) (g : G) (j : Label v) : ℝ :=
  A.val a (x + dt v q j) (g * colour v j)

variable [Fintype G]

def unitFee (q : ℕ) := log q / (Fintype.card v.inertia : ℝ)

/-- Cross-seam cap. Used only for opposite (hence unequal) times. -/
def cap (q : ℕ) (x : ℝ) (k : Label v) :=
  unitFee v q * min (exp x) (exp (x + dt v q k))

/-- Contact for distinct points. -/
def contact (q : ℕ) (x : ℝ) (k j : Label v) :=
  unitFee v q * min (exp (x + dt v q k)) (exp (x + dt v q j)) +
    if dt v q k = dt v q j then
      v.ramification (x + dt v q k) ((colour v k)⁻¹ * colour v j) else 0

def rate (q : ℕ) (x : ℝ) (k : Label v) (ord : Bool) (j : Label v) : ℝ := by
  classical
  exact if j = base v then cap v q x k
    else min (cap v q x k) (if ord then contact v q x (base v) j
      else if j = k then cap v q x k else contact v q x k j)

/-- Red plus blue weight on the full orbit, with no pin present. -/
def term (q : ℕ) (A : Seam S G) (a c : S) (x : ℝ) (g : G)
    (k : Label v) (ord : Bool) (j : Label v) : ℝ :=
  (weight v q A a x g j + weight v q A c x g j) * rate v q x k ord j

variable {M : ℝ}

abbrev Bounded (M : ℝ) := Shifts M × v.inertia

def lift : Bounded v M ↪ Label v where
  toFun j := (j.1.val.val,j.2)
  inj' := by
    intro i j e
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst e))) (congrArg (fun z : Label v => z.2) e)

omit [Fintype G] in
theorem lift_ne (j : Bounded v M) : lift v j ≠ base v :=
  fun h => j.1.property (congrArg Prod.fst h)

omit [Fintype G] in
theorem weight_base (q : ℕ) (a : S) (x : ℝ) (g : G) :
    weight v q A a x g (base v) = A.val a x g := by
  simp [weight,dt,colour,base,PrimeChart.coset]

theorem rate_lift (r : Primes M) (x : ℝ) (k : Bounded v M)
    (ord : Bool) (j : Bounded v M) :
    rate v r.val.val x (lift v k) ord (lift v j) =
      min ((v.orbit r).coeffAt x k)
        (if ord then (v.orbit r).coeffAt x j else (v.orbit r).charge x k j) := by
  classical
  rw [rate,if_neg (lift_ne v j)]
  have h : dt v r.val.val (base v) ≠ dt v r.val.val (lift v j) := by
    have hd := (displacement r.property j.1.property)
    have pos : 0 < |(j.1.val.val:ℝ) * log r.val.val| :=
      (log_pos (by norm_num : (1:ℝ)<2)).trans_le (hd.1.trans hd.2)
    simpa [dt,base,lift,ne_comm] using abs_pos.mp pos
  cases ord
  · simp only [Bool.false_eq_true,if_false]
    rw [OrbitData.charge]
    by_cases e : j = k
    · subst j; rw [if_pos rfl,if_pos rfl]; rfl
    rw [if_neg (fun he => e ((lift v).injective he)),if_neg e]
    rfl
  · simp only [if_true,contact,if_neg h,add_zero]
    rw [show dt v r.val.val (base v) = 0 from by simp [dt,base],add_zero]
    rfl

end SlotBridge.Orbit
