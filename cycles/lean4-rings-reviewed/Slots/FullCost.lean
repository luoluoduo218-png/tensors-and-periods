import Slots.Orbit

/-! Completeness of the finite chart list for Rule 3. In the result
the sum is over all integer shifts, before imposing any band. -/
set_option autoImplicit false
noncomputable section
open Finset Real ATG.Cycle ATG.Cycle.Fine
open scoped Classical
namespace SlotBridge.Orbit

variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G}
    (v : PrimeChart G) {M x ρ : ℝ} {g : G} {a c : S} {q : ℕ}

theorem blue_active (hq : q.Prime) (wc : window A c (-M) (-1))
    (hx : x ∈ Set.Icc 1 M) {j : Label v} (h : 0 < weight v q A c x g j) :
    (∃ r : Primes M, r.val.val = q) ∧ ∃ i : Bounded v M, lift v i = j := by
  obtain ⟨r,i,m⟩ := ATG.Cycle.Fine.complete hq j.1 hx (wc _ _ h)
  exact ⟨r,⟨i,j.2⟩, Prod.ext m rfl⟩

theorem red_only (hq : q.Prime) (ha : thin A M ρ a) (le : ρ < log 2)
    (hx : 0 < A.val a x g) {j : Label v} (h : 0 < weight v q A a x g j) :
    j = base v := by
  obtain ⟨m,i⟩ := oneLabel hq j.1 ha le hx (h := colour v j) h
  refine Prod.ext m (Subtype.ext ?_)
  simpa [colour,PrimeChart.coset,m] using i

variable [Fintype G]

theorem full_sum (F : Functions A) (r : Primes M) (ha : thin A M ρ a) (le : ρ < log 2)
    (hc : A.cut c) (wc : window A c (-M) (-1))
    (hx : 0 < A.val a x g) (k : Bounded v M) (ord : Bool) :
    HasSum (term v r.val.val A a c x g (lift v k) ord)
      ((v.orbit r).test A c a x g k ord) := by
  let f := term v r.val.val A a c x g (lift v k) ord
  let D := (univ : Finset (Bounded v M)).map (lift v)
  have ca : A.cut a := by obtain ⟨_,_,_,_,_,_,t,_⟩ := ha; exact t
  have xw : x ∈ Set.Icc 1 M := thin_window ha x g hx
  have ra (j : Label v) (ne : j ≠ base v) : weight v r.val.val A a x g j = 0 :=
    le_antisymm (le_of_not_gt fun h => ne (red_only v r.property ha le hx h)) (F.nn _ ca _ _)
  have outside (j : Label v) (hj : j ∉ insert (base v) D) : f j = 0 := by
    rw [mem_insert,not_or] at hj
    have bc : weight v r.val.val A c x g j = 0 := by
      refine le_antisymm (le_of_not_gt fun h => hj.2 ?_) (F.nn _ hc _ _)
      obtain ⟨i,hi⟩ := (blue_active v r.property wc xw h).2
      exact mem_map.mpr ⟨i,mem_univ _,hi⟩
    simp [f,term,ra j hj.1,bc]
  have nb : base v ∉ D := by
    intro h
    obtain ⟨i,_,e⟩ := mem_map.mp h
    exact lift_ne v i e
  have bc : A.val c x g = 0 := le_antisymm
    (le_of_not_gt fun h => separated a c (thin_window ha) wc x g ⟨hx,h⟩) (F.nn _ hc _ _)
  have atBase : f (base v) = A.val a x g * (v.orbit r).coeffAt x k := by
    simp only [f,term,weight_base,bc,add_zero,rate,if_pos rfl]
    rfl
  have exactSum := hasSum_sum_of_ne_finset_zero outside
  rw [sum_insert nb,atBase] at exactSum
  unfold D at exactSum
  rw [Finset.sum_map] at exactSum
  rw [OrbitData.test]
  convert exactSum using 2
  symm
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,term,ra _ (lift_ne v i),zero_add,rate_lift]
  rfl

end SlotBridge.Orbit
