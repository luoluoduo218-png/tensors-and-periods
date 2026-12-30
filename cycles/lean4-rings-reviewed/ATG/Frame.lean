import ATG.Forest

/-! The first-volume interface at a fixed finite set of wide corners.
We demand vanishing of maps on double slots (the frame rules), not
subobject inclusions, and concentration for forests, not for cycles. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ATG.Cycle.Fine
variable {S G V : Type} [AddCommGroup S] [Group G] [NormedAddCommGroup V]
    {n : ℕ} {A : Seam S G} {P : S →+ V} {H : Arithmetic (Edge n) P}
    {c : S} {M : ℝ}

structure Diagram (A : Seam S G) (H : Arithmetic (Edge n) P) (T : Atlas A c M)
    (x d : Edge n → S) (b : Edge n → ℝ) (h : ℕ → S) where
  C : Type
  [cat : Category.{0} C]
  [abelian : Abelian C]
  len : Length C
  W : C
  edge : ℕ → Subobject W
  aux : ℕ → Subobject W
  first : aux 0 = edge 0
  last : Bool → Subobject W
  step : ∀ i, i < n+1 → Square (aux i) (edge (i+1)) (aux (i+1))
  rule4 : ∀ i (hi : i < n+1), commonUnits A (h i) (atEdge d (i+1)) (h (i+1)) →
    (step i hi).rise = 0
  stop : Square (aux (n+1)) (last false) (last true)
  rule3 : (∀ v, 0 ≤ T.duration (h (n+1)) v ∧
      ∀ t ∈ T.tests (h (n+1)) v, t ≤ T.duration (h (n+1)) v) → stop.rise = 0
  branch : ∀ j, Branch (pathSpan edge (n+1)) (last j)
  monic : Mono (branch true).f
  top : Forest len (face (fun u => actual A H b (vertex x d u)) true)
    (cokernel (pathSpan edge (n+1)).arrow)
  belowClose : Forest len (face (fun u => actual A H b (vertex x d u)) false)
    (branch false).source
  belowMark : Forest len (face (pinCube A H b x d (T.price (h (n+1)))) false)
    (branch true).source

attribute [instance] Diagram.cat Diagram.abelian
namespace Diagram
variable {T : Atlas A c M} {x d : Edge n → S} {b : Edge n → ℝ} {h : ℕ → S}
    (F : Diagram A H T x d b h)

def sections : Sections n where
  L := Subobject F.W
  len := fun a => F.len.val (a : F.C)
  mono := F.len.monotone
  total := F.len.val F.W
  edge := F.edge
  aux := F.aux
  sameFirst := F.first
  finalCut := F.last
  target := F.len.val (cokernel (pathSpan F.edge (n+1)).arrow)
  source := fun j => F.len.val (F.branch j).source
  image := fun j => F.len.val (F.branch j).source - F.len.val (Limits.kernel (F.branch j).f)
  rank := fun _ => sub_le_self _ (F.len.nn _)
  injectiveMark := by
    haveI := F.monic
    exact sub_eq_self.mpr (F.len.noLoss (F.branch true).f)
  exactH0 := fun j => (F.branch j).lengths F.len

theorem laws : SlotLaws A H T x d b h F.sections where
  rule4 := fun i hi u => (F.step i hi).contain (F.rule4 i hi u)
  rule3 := fun p => F.stop.contain (F.rule3 p)
  closeEuler := by
    rw [faces]
    exact congrArg₂ (· - ·) F.top.euler F.belowClose.euler
  markEuler := by
    rw [faces,commonFace]
    exact congrArg₂ (· - ·) F.top.euler F.belowMark.euler

theorem loss :
    F.sections.source false - F.sections.image false =
      F.len.val (Limits.kernel (F.branch false).f) := by
  change F.len.val _ - (F.len.val _ - _) = _
  ring
end Diagram

/-- Only finitely many corners need to be wide, separately for each
diagram. The width need not be independent of the subdivision. -/
def Frames (A : Seam S G) (H : Arithmetic (Edge n) P)
    (base : Edge n → ℝ) (T : Atlas A c M) : Prop :=
  ∀ (x d : Edge n → S) (h : ℕ → S),
    d (close n) = c → A.cut c → window A c (-M) (-1) →
    (∀ j ≤ n+1, A.cut (atEdge d j)) →
    h 0 = atEdge d 0 → (∀ j ≤ n+1, A.cut (h j)) →
    (∃ ρ, 0 < ρ ∧ ρ < T.radius ∧ thin A M ρ (h (n+1))) → T.admissible (h (n+1)) →
    ∃ need : Subsets n → ℝ, ∀ t, 0 ≤ t → (∀ j, need j ≤ t) →
      Nonempty (Diagram A H T x d (lifted base t) h)

theorem Frames.slots {base : Edge n → ℝ} {T : Atlas A c M}
    (f : Frames A H base T) : SourceSlots A H base T := by
  intro x d h e a w cuts first guards band pay
  obtain ⟨need,ok⟩ := f x d h e a w cuts first guards band pay
  refine ⟨need,fun t pt large => ?_⟩
  obtain ⟨F⟩ := ok t pt large
  exact ⟨F.sections,F.laws⟩

end ATG.Cycle.Fine
