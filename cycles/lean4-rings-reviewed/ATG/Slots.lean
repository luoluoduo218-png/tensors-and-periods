import ATG.Integral

/-! The finite wide diagram used for one leaf. The input consists of
pointwise consequences of the V1 slot definition, forest bound and
frame rules. It does not compare two Euler numbers. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
variable {A : Seam S G} {P : S →+ V} {H : Arithmetic (Edge n) P}

def pathSpan {L : Type} [SemilatticeSup L] [OrderBot L] (e : ℕ → L) (k : ℕ) :=
  (range (k+1)).sup e

/-- H⁰ at the top, its subobjects, and the two arrows of path slots.
false = close by c, true = put the mark at the path endpoint.
The paths themselves are forests with wide corners, so their Euler
numbers are the lengths of their H⁰. Only the marked cone is a forest. -/
structure Sections (n : ℕ) where
  L : Type
  [joinL : SemilatticeSup L]
  [botL : OrderBot L]
  len : L → ℝ
  mono : Monotone len
  total : ℝ
  edge : ℕ → L
  aux : ℕ → L
  sameFirst : aux 0 = edge 0
  finalCut : Bool → L
  target : ℝ
  source : Bool → ℝ
  image : Bool → ℝ
  rank : ∀ b, image b ≤ source b
  injectiveMark : image true = source true
  exactH0 : ∀ b, target = image b +
    (total - len (pathSpan edge (n+1) ⊔ finalCut b))

attribute [instance] Sections.joinL Sections.botL

/-- The scalar value of an absolute-label test in Rule 4. -/
def commonUnits (A : Seam S G) (s t u : S) : Prop :=
  ∀ a b c : ℝ, ∀ g j k : G,
    0 < A.val s (a-b) (g*j⁻¹) → 0 < A.val t (b-c) (j*k⁻¹) →
    Real.exp a * A.val s (a-b) (g*j⁻¹) + Real.exp b * A.val t (b-c) (j*k⁻¹) ≤
    Real.exp a * A.val u (a-c) (g*k⁻¹)

/-- Projection of the two V1 zero maps to H⁰. A zero composite to
the quotient by two images means containment in their join. -/
structure SlotLaws (A : Seam S G) (H : Arithmetic (Edge n) P)
    {M : ℝ} {c : S} (T : Atlas A c M)
    (x d : Edge n → S) (b : Edge n → ℝ) (h : ℕ → S)
    (U : Sections n) : Prop where
  rule4 : ∀ i < n+1, commonUnits A (h i) (atEdge d (i+1)) (h (i+1)) →
    U.aux (i+1) ≤ U.aux i ⊔ U.edge (i+1)
  rule3 : (∀ v, 0 ≤ T.duration (h (n+1)) v ∧
      ∀ t ∈ T.tests (h (n+1)) v, t ≤ T.duration (h (n+1)) v) →
    U.finalCut true ≤ U.aux (n+1) ⊔ U.finalCut false
  closeEuler : U.target - U.source false = mixed (fun u => actual A H b (vertex x d u))
  markEuler : U.target - U.source true = mixed (pinCube A H b x d (T.price (h (n+1))))

/-- One simultaneous widening. The indices enumerate subsets of the cuts:
all path edges, auxiliary guards, closing seam and pole. A finite threshold
in each corner is enough. No hypothesis of a width uniform in the mesh. -/
abbrev Subsets (n : ℕ) := Fin (2*(n+2)+2) → Bool

def lifted (base : Edge n → ℝ) (t : ℝ) (i : Edge n) := base i + t

def SourceSlots (A : Seam S G) (H : Arithmetic (Edge n) P)
    (base : Edge n → ℝ) {M : ℝ} {c : S} (T : Atlas A c M) : Prop :=
  ∀ (x d : Edge n → S) (h : ℕ → S),
    d (close n) = c → A.cut c → window A c (-M) (-1) →
    (∀ j ≤ n+1, A.cut (atEdge d j)) →
    h 0 = atEdge d 0 → (∀ j ≤ n+1, A.cut (h j)) →
    (∃ ρ, 0 < ρ ∧ ρ < T.radius ∧ thin A M ρ (h (n+1))) → T.admissible (h (n+1)) →
    ∃ need : Subsets n → ℝ, ∀ t, 0 ≤ t → (∀ j, need j ≤ t) →
      ∃ U, SlotLaws A H T x d (lifted base t) h U

theorem widen {J : Type} [Fintype J] (need : J → ℝ) :
    ∃ t, 0 ≤ t ∧ ∀ j, need j ≤ t := by
  classical
  refine ⟨∑ j, |need j|,sum_nonneg (fun _ _ => abs_nonneg _),fun j => ?_⟩
  exact (le_abs_self _).trans <| single_le_sum (f := fun j => |need j|)
    (fun _ _ => abs_nonneg _) (mem_univ j)

variable (D : Spectral.Family V Ω) (s : ℝ)
theorem leaf {M δ wij amount : ℝ} {c : S} (T : Atlas A c M)
    (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (base b : Edge n → ℝ) (x d : Edge n → S) (h : ℕ → S)
    (ch : Chain A (atEdge d) h (n+1)) (pay : T.admissible (h (n+1)))
    (U : Sections n) (laws : SlotLaws A H T x d b h U)
    (contact : Contact s (∏ i, pinCoeffs A d (T.price (h (n+1))) i) amount wij δ) :
    Division (prev n) (actual A H base) δ x d amount wij := by
  let q := T.price (h (n+1))
  have cone : box (actual A H base) x d =
      U.total - U.len (pathSpan U.edge (n+1) ⊔ U.finalCut false) -
      (U.source false - U.image false) := by
    rw [shift A H D s normal base b]
    change mixed (fun u => actual A H b (vertex x d u)) = _
    rw [← laws.closeEuler, U.exactH0 false]
    ring
  -- The negative length is source - image, never discarded as zero.
  have marked : U.total - U.len (pathSpan U.edge (n+1) ⊔ U.finalCut true) =
      s * (pathMass A.μ d * q) := by
    have eq := laws.markEuler
    rw [U.exactH0 true,U.injectiveMark,pinValue A H D s normal] at eq
    simpa only [add_sub_cancel_left] using eq
  -- Match the actual pin cube at this same top twist.
  let m := widths (pinBase b q) (src A) (incoming A) (fixed x d)
  have zero : incomingPin A d ((prev n).symm (close n)) = 0 := by
    unfold incomingPin
    rw [Equiv.apply_symm_apply,path,Function.update_self,map_zero]
  refine Division.leaf {
    L := U.L
    len := U.len
    mono := U.mono
    total := U.total
    n := n+1
    edge := U.edge
    guard := U.aux
    path := pathSpan U.edge (n+1)
    incl := fun i hi => le_sup (f := U.edge) (mem_range.mpr (Nat.lt_succ_of_le hi))
    first := U.sameFirst.le
    step := fun i hi => laws.rule4 i hi (absoluteLabels A (ch.step i hi))
    closing := U.finalCut false
    pole := U.finalCut true
    last := laws.rule3 (T.pays pay)
    loss := U.source false - U.image false
    nonneg := sub_nonneg.mpr (U.rank false)
    cone := cone
    scale := s
    w := m
    a := pinCoeffs A d q
    d := incomingPin A d
    energy := pinEnergy (P := P) D x d
    j := (prev n).symm (close n)
    zero := zero
    marked := ?_
    contact := contact }
  rw [pinned _ (predecessor (n+2)) _ _ _ _ _ zero,pinProd]
  exact marked

end ATG.Cycle.Fine
