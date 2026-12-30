import Ring.Matching
import Axis.CellCycle

/-! Inertia on a subset of the axes (Vol. I L5744–5756) is needed
for the corollaries only. A zero packet permits the zero allowance even
if its two masses are nonzero. We use the same actual cohomology objects. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}


def Gone (W : Diagram n L) (X : Divisor n L) (j : ℤ) : Prop :=
  IsZero ((Hfun W.Big j).obj (W.R X))

def degreeLength (W : Diagram n L) (X : Divisor n L) (j : ℤ) : ℝ :=
  W.len.val (finiteH W X j).small

theorem degree_nn (W : Diagram n L) (X : Divisor n L) (j : ℤ) : 0 ≤ degreeLength W X j :=
  W.len.nn _

theorem zero_degree {W : Diagram n L} {X : Divisor n L} {j : ℤ} (z : Gone W X j) :
    degreeLength W X j = 0 := by
  apply W.len.zero
  have y := IsZero.of_iso z (finiteH W X j).iso
  rw [IsZero.iff_id_eq_zero]
  apply W.embed.map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp y

variable [MeasurableSpace G]

def SubsetInertia (W : Diagram n L) (D : Spectrum G Ω) : Prop :=
  ∀ (X : Divisor n L) (V : Finset (Edge n)) (s : Label n → Signed G),
    (∀ e, key e ⊆ V → Allowance D (X.profile e) (s e)) →
    (∀ e, ¬key e ⊆ V → s e = 0) →
    ((∀ i ∈ V, widthsOf X i ≤ -Cells.fees s i) → ∀ j : ℤ, j < V.card → Gone W X j) ∧
    ((∀ i ∈ V, Cells.fees s i ≤ widthsOf X i) →
      ∀ j : ℤ, (n:ℤ)+3-V.card < j → Gone W X j)

variable {W : Diagram n L} {D : Spectrum G Ω} {X : Divisor n L}

theorem subset_wide (h : SubsetInertia W D) : WideLaw W D := by
  intro Y s c b j hj
  apply (h Y univ s (fun a _ => c a) fun a t => absurd (subset_univ _) t).2 (fun i _ => b i) j
  simpa [Fintype.card_fin] using hj

omit [MeasurableSpace G] in
theorem silent_allowance {x : Signed G} (z : D.fourier x = 0) : Allowance D x 0 := by
  have e : ATG.Cycle.Fine.Analytic.Effective (0 : Signed G) := fun _ _ => le_rfl
  have sw : Switch D x 0 := ⟨0,0,e,e,by rw [map_zero,z],by rw [map_zero,z,neg_zero],by simp⟩
  exact ⟨0,0,sw,sw,fun _ _ h => (lt_irrefl (0:ℝ)) h.1,by simp⟩

omit [Group G] in
theorem no_charges (i : Edge n) : Cells.fees (G:=G) 0 i = 0 := by
  simp [Cells.fees,Paper.mu,Paper.nu]

theorem independent_window (h : SubsetInertia W D) (u : circle X D) (z : widthsOf X = 0) :
    ∀ j : ℤ, j < ((n+3)/2 : ℕ) ∨ (n:ℤ)+3-((n+3)/2 : ℕ) < j → Gone W X j := by
  have silent (e : Label n) (s : key e ⊆ bSide n) : D.fourier (X.profile e) = 0 := by
    apply u e
    intro i r
    rw [r,key_chart,rim_pair] at s
    exact separates i (s (by simp [ends])) (s (by simp [ends]))
  obtain ⟨l,r⟩ := h X (bSide n) 0 (fun e s => silent_allowance (silent e s)) (fun _ _ => rfl)
  rw [bCard] at l r
  rintro j (a|a)
  · exact l (fun i _ => by rw [z,no_charges]; simp) j a
  · exact r (fun i _ => by rw [z,no_charges]; simp) j a

theorem even_window (h : SubsetInertia W D) (u : circle X D) (z : widthsOf X = 0)
    {k : ℕ} (eq : n+3 = 2*k) : ∀ j : ℤ, j ≠ k → Gone W X j :=
  fun j hj => independent_window h u z j (by omega)

theorem odd_window (h : SubsetInertia W D) (u : circle X D) (z : widthsOf X = 0)
    {k : ℕ} (eq : n+3 = 2*k+1) : ∀ j : ℤ, j ≠ k → j ≠ (k:ℤ)+1 → Gone W X j :=
  fun j hj hj' => independent_window h u z j (by omega)

omit [MeasurableSpace G] in
theorem even_collapse {k : ℕ} (h : ∀ j : ℤ, j ≠ k → Gone W X j) :
    chi W X = (-1:ℝ)^k * degreeLength W X k := by
  rw [← (sums W X).tsum_eq,tsum_eq_single (k:ℤ)]
  · change (-1:ℝ)^(k:ℤ) * degreeLength W X k = _
    rw [zpow_natCast]
  · intro j ne
    change (-1:ℝ)^j * degreeLength W X j = 0
    rw [zero_degree (h j ne),mul_zero]

omit [MeasurableSpace G] in
theorem odd_collapse {k : ℕ} (h : ∀ j : ℤ, j ≠ k → j ≠ (k:ℤ)+1 → Gone W X j) :
    chi W X = (-1:ℝ)^k * (degreeLength W X k - degreeLength W X ((k:ℤ)+1)) := by
  let s : Finset ℤ := {(k:ℤ),(k:ℤ)+1}
  have a : HasSum (termAt W X) (∑ i ∈ s, termAt W X i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j nj
    simp only [s,mem_insert,mem_singleton,not_or] at nj
    change (-1:ℝ)^j * degreeLength W X j = 0
    rw [zero_degree (h j nj.1 nj.2),mul_zero]
  rw [(sums W X).unique a,show s = {(k:ℤ),(k:ℤ)+1} from rfl,sum_pair (by omega)]
  change (-1:ℝ)^(k:ℤ) * degreeLength W X k +
    (-1:ℝ)^((k:ℤ)+1) * degreeLength W X ((k:ℤ)+1) = _
  rw [← Nat.cast_succ,zpow_natCast,zpow_natCast,pow_succ]
  ring

end RingPaper
