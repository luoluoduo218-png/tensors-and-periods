import Slots.Nested
import Slots.Closing

/-! Section 4.2 of the cycle manuscript, without any Euler hypotheses.
The propagation inequalities yield the actual surjection and its
kernel, independent of the comparison of lengths. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Propagation

variable {C : Type} [Category.{0} C] [Abelian C] {n : ℕ} (W : WideCube (Tag n) C)

def spanTo (k : ℕ) := W.span ∅ (edges (edgeTag n) k)
def side (z : Bool) := W.span ∅ (Link.labels (finishing n z))

theorem side_eq (z : Bool) :
    side W z = spanTo W (n+2) ⊔ W.image ∅ (lastTag n z) := by
  unfold side spanTo finishing
  rw [Link.labels,path_labels,WideCube.span,WideCube.span,Finset.sup_insert,sup_comm]

def Step : Prop := ∀ i < n+1,
  W.rise ∅ {guardTag n i,edgeTag n (i+1)} (guardTag n (i+1)) = 0

def Stop : Prop :=
  W.rise ∅ {guardTag n (n+1),lastTag n false} (lastTag n true) = 0

theorem contains (a b g : Tag n) (z : W.rise ∅ {a,b} g = 0) :
    W.image ∅ g ≤ W.image ∅ a ⊔ W.image ∅ b :=
  (W.square ∅ g a b).contain (W.square_vanish ∅ g a b z)

theorem guard_le (h : Step W) (i : ℕ) (hi : i ≤ n+1) :
    W.image ∅ (guardTag n i) ≤ spanTo W (i+1) := by
  have edge (j : ℕ) : W.image ∅ (edgeTag n j) ≤ spanTo W (j+1) :=
    le_sup (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self j)))
  induction i with
  | zero => exact edge 0
  | succ i ih =>
    have grow : spanTo W (i+1) ≤ spanTo W (i+1+1) := by
      unfold spanTo WideCube.span edges
      apply Finset.sup_mono
      exact image_subset_image (range_mono (by omega))
    exact (contains W _ _ _ (h i hi)).trans
      (sup_le ((ih (by omega)).trans grow) (edge _))

theorem inclusion (h : Step W) (z : Stop W) : side W true ≤ side W false := by
  rw [side_eq,side_eq]
  exact sup_le le_sup_left
    ((contains W _ _ _ z).trans (sup_le_sup_right (guard_le W h _ le_rfl) _))

/-- The source is the quotient for the pin, the target for the closing seam. -/
def surjection (h : Step W) (z : Stop W) :
    W.slot ∅ (Link.labels (finishing n true)) ⟶ W.slot ∅ (Link.labels (finishing n false)) :=
  Nested.onto (inclusion W h z)

theorem top (h : Step W) (z : Stop W) :
    W.proj ∅ (Link.labels (finishing n true)) ≫ surjection W h z =
      W.proj ∅ (Link.labels (finishing n false)) :=
  Nested.projects _

instance (h : Step W) (z : Stop W) : Epi (surjection W h z) := epi_of_epi_fac (top W h z)

theorem exact_sequence (h : Step W) (z : Stop W) :
    (Nested.sequence (inclusion W h z)).ShortExact :=
  Nested.short_exact _

def kernel_iso (h : Step W) (z : Stop W) :
    kernel (surjection W h z) ≅ cokernel (Subobject.ofLE _ _ (inclusion W h z)) :=
  Nested.kernel_iso _

end SlotBridge.Propagation
