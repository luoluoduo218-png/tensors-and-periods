import Trace.Sign
import Axis.CellShift

/-! Relabelling all unordered pairs. A permutation sends the new axis
number to its old number. The old profile is read in the requested order,
including for pairs outside the prescribed cycle. -/
set_option autoImplicit false
noncomputable section
open Finset SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber

variable {n : ℕ} {i j : Edge n}

def pick (i j : Edge n) (h : i ≠ j) : Label n :=
  if l : i < j then (covers l).exists.choose
  else (covers (lt_of_le_of_ne (le_of_not_gt l) h.symm)).exists.choose

theorem ascending (h : i < j) : ordered (pick i j h.ne) = (i,j) := by
  rw [pick,dif_pos h]
  exact (covers h).exists.choose_spec

theorem descending (h : j < i) : ordered (pick i j h.ne') = (j,i) := by
  rw [pick,dif_neg (not_lt_of_ge h.le)]
  exact (covers h).exists.choose_spec

theorem pick_key (i j : Edge n) (h : i ≠ j) : key (pick i j h) = {i,j} := by
  rcases lt_or_gt_of_ne h with l|l
  · rw [key,ascending l]
  · rw [key,descending l,pair_comm]

theorem pick_comm (h : i ≠ j) : pick i j h = pick j i h.symm := by
  apply key_injective
  rw [pick_key,pick_key,pair_comm]

theorem pick_ordered (e : Label n) :
    pick (ordered e).1 (ordered e).2 (forward e).ne = e :=
  ordered_injective (ascending (forward e))

variable (σ : Equiv.Perm (Edge n))

def label (e : Label n) : Label n :=
  pick (σ (ordered e).1) (σ (ordered e).2) (σ.injective.ne (forward e).ne)

theorem key_label (e : Label n) : key (label σ e) = (key e).image σ := by
  rw [label,pick_key]
  simp [key]

def labels : Equiv.Perm (Label n) := by
  classical
  refine Equiv.ofBijective (label σ) (Finite.injective_iff_bijective.mp ?_)
  intro e f h
  exact key_injective (Finset.image_injective σ.injective
    ((key_label σ e).symm.trans ((congrArg key h).trans (key_label σ f))))

theorem key_labels (e : Label n) : key (labels σ e) = (key e).image σ := key_label σ e

variable {G : Type} [Group G]

def read (F : Label n → Signed G) (i j : Edge n) (h : i ≠ j) : Signed G :=
  if i < j then F (pick i j h) else flip (F (pick i j h))

def profiles (F : Label n → Signed G) (e : Label n) : Signed G :=
  read F (σ (ordered e).1) (σ (ordered e).2) (σ.injective.ne (forward e).ne)

variable (F : Label n → Signed G)

theorem profiles_apply (e : Label n) :
    profiles σ F e = if σ (ordered e).1 < σ (ordered e).2
      then F (labels σ e) else flip (F (labels σ e)) := rfl

theorem read_swap (h : i ≠ j) : read F j i h.symm = flip (read F i j h) := by
  rw [read,read,pick_comm h]
  rcases lt_or_gt_of_ne h with l|l
  · rw [if_pos l,if_neg (not_lt_of_ge l.le)]
  · rw [if_neg (not_lt_of_ge l.le),if_pos l,flip_flip]

theorem read_ordered (e : Label n) :
    read F (ordered e).1 (ordered e).2 (forward e).ne = F e := by
  rw [read,if_pos (forward e),pick_ordered]

theorem read_congr {u v : Edge n} (a : i = u) (b : j = v) (h : i ≠ j) (k : u ≠ v) :
    read F i j h = read F u v k := by
  subst u v
  rfl

theorem read_ascending (h : i < j) :
    read (profiles σ F) i j h.ne = read F (σ i) (σ j) (σ.injective.ne h.ne) := by
  rw [read,if_pos h]
  have q := ascending h
  unfold profiles
  apply read_congr <;> rw [q]

theorem read_profiles (i j : Edge n) (h : i ≠ j) :
    read (profiles σ F) i j h = read F (σ i) (σ j) (σ.injective.ne h) := by
  rcases lt_or_gt_of_ne h with l|l
  · exact read_ascending σ F l
  · rw [read_swap _ l.ne,read_ascending σ F l,read_swap F (σ.injective.ne l.ne)]

theorem profiles_inv : profiles σ.symm (profiles σ F) = F := by
  funext e
  rw [profiles,read_profiles]
  exact (read_congr F (σ.apply_symm_apply _) (σ.apply_symm_apply _) _ _).trans (read_ordered F e)

variable {L : Level G}

def relabel (X : Divisor n L) : Divisor n L := ⟨fun i => X.pole (σ i),profiles σ X.profile⟩

theorem relabel_inv (X : Divisor n L) : relabel σ.symm (relabel σ X) = X := by
  apply Divisor.ext
  · funext e
    simp [relabel]
  · exact profiles_inv σ _

theorem relabel_reference [Fintype G] : relabel σ (reference n L) = reference n L := by
  apply Divisor.ext
  · rfl
  funext e
  simp [relabel,Cells.reference,profiles_apply,flip_zero]

theorem relabel_le [Fintype G] {X Y : Divisor n L} (h : LEq X Y) : LEq (relabel σ X) (relabel σ Y) := by
  refine ⟨fun i => h.1 (σ i),?_⟩
  intro e t g
  change ((profiles σ X.profile e) g).val t ≤ ((profiles σ Y.profile e) g).val t
  rw [profiles_apply,profiles_apply]
  split
  · exact h.2 _ _ _
  · rw [flip_apply,flip_apply]
    exact mul_le_mul_of_nonneg_left (h.2 _ _ _) (Real.exp_pos _).le

theorem relabel_single {X Y : Divisor n L} (h : Single X Y) :
    Single (relabel σ X) (relabel σ Y) := by
  rcases h with ⟨p,i,a⟩ | ⟨p,e,b⟩
  · left
    refine ⟨congrArg (profiles σ) p,σ.symm i,fun j ne => a _ ?_⟩
    exact fun t => ne (σ.eq_symm_apply.mpr t)
  · right
    refine ⟨congrArg (fun w : Edge n → Pole L => fun i => w (σ i)) p,(labels σ).symm e,?_⟩
    intro f ne
    have hf : labels σ f ≠ e := fun t => ne ((labels σ).eq_symm_apply.mpr t)
    simp only [relabel,profiles_apply,b _ hf]

theorem relabel_increase (X : Divisor n L) (i : Edge n) (P : Pole L) :
    relabel σ (increase X i P) = increase (relabel σ X) (σ.symm i) P := by
  apply Divisor.ext
  · funext j
    simp [relabel,Cells.increase,σ.eq_symm_apply]
  · rfl

end RingPaper.Renumber
