import Trace.Pull

/-! A concrete listing of the axes, and the walk that reads each old profile
in the direction of travel. The storage convention flips only the closing
factor; rotations and reversals act on the actual old profiles. -/
set_option autoImplicit false
noncomputable section
open Finset SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber

variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] {L : Level G}
variable (X : Divisor n L)

def walk (i : Edge n) : Signed G :=
  read X.profile (σ i) (σ (after n i)) (σ.injective.ne (next_ne i).symm)

theorem walk_identity : oriented (rim X) = walk (Equiv.refl _) X := by
  funext i
  have a : AllPairs.ordered (Sum.inl (Sum.inl i) : Label n) =
      if i = close n then (after n i,i) else (i,after n i) := rim_order i
  have u := read_ordered X.profile (Sum.inl (Sum.inl i))
  rw [oriented,rim,← u]
  unfold walk
  split
  · rename_i e
    rw [if_pos e] at a
    rw [← read_swap]
    apply read_congr <;> rw [a] <;> rfl
  · rename_i e
    rw [if_neg e] at a
    apply read_congr <;> rw [a] <;> rfl

theorem walk_relabel : oriented (rim (relabel σ X)) = walk σ X := by
  rw [walk_identity]
  funext i
  exact read_profiles σ X.profile i (after n i) _

theorem rim_relabel : rim (relabel σ X) = oriented (walk σ X) := by
  rw [← walk_relabel,oriented_twice]

def rotateBy (k : Edge n) : Equiv.Perm (Edge n) := (Equiv.addRight k).trans σ

def reflect : Equiv.Perm (Edge n) := (Fin.revPerm.trans (after n)).trans σ

theorem reflect_step (i : Edge n) : reflect σ (after n i) = σ i.rev := by
  change σ (after n (after n i).rev) = _
  rw [finRotate_succ_apply,finRotate_succ_apply,Fin.rev_add,sub_add_cancel]

theorem reflect_root : reflect σ 0 = σ 0 := by
  change σ (after n (0 : Edge n).rev) = _
  rw [finRotate_succ_apply,Fin.rev_zero,Fin.last_add_one]

theorem walk_rotate (k : Edge n) : walk (rotateBy σ k) X = fun i => walk σ X (i+k) := by
  funext i
  apply read_congr
  · rfl
  · change σ (after n i + k) = σ (after n (i+k))
    rw [finRotate_succ_apply,finRotate_succ_apply,add_right_comm]

theorem walk_reflect : walk (reflect σ) X = fun i => flip (walk σ X i.rev) := by
  funext i
  unfold walk
  rw [← read_swap]
  exact read_congr _ rfl (reflect_step σ i) _ _

theorem rim_rotate (k : Edge n) :
    rim (relabel (rotateBy σ k) X) = reroot (rim (relabel σ X)) k := by
  rw [rim_relabel,walk_rotate,reroot,walk_relabel]

theorem rim_reflect :
    rim (relabel (reflect σ) X) = backwards (rim (relabel σ X)) := by
  rw [rim_relabel,walk_reflect,backwards,walk_relabel]

variable [Fintype G] (D : Spectrum G Ω)

theorem trace_rotate (k : Edge n) :
    traceSum D (rim (relabel (rotateBy σ k) X)) = traceSum D (rim (relabel σ X)) := by
  rw [rim_rotate,trace_reroot]

theorem trace_reflect :
    traceSum D (rim (relabel (reflect σ) X)) = traceSum D (rim (relabel σ X)) := by
  rw [rim_reflect,trace_backwards]

variable [MeasurableSpace G]

def OnCycle : Prop :=
  ∀ e ∈ graph X D, ∃ i, e = ({σ i,σ (after n i)} : Finset (Edge n))

theorem key_rim (i : Edge n) : key (Sum.inl (Sum.inl i)) = ends i := by
  rw [key_chart,rim_pair]

variable [MeasurableSingletonClass G]

theorem on_iff : OnCycle σ X D ↔ circle (relabel σ X) D := by
  classical
  unfold OnCycle
  rw [← graph_relabel σ X D]
  constructor
  · intro h e ne
    by_contra u
    have a : key e ∈ graph (relabel σ X) D := by
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by rwa [Paper.transform_eq]⟩,rfl⟩
    obtain ⟨i,t⟩ := h _ (mem_image_of_mem _ a)
    apply ne i
    apply key_injective
    apply image_injective σ.injective
    rw [key_rim]
    simpa only [ends,image_insert,image_singleton] using t
  · intro h p a
    obtain ⟨q,b,rfl⟩ := mem_image.mp a
    obtain ⟨e,v,rfl⟩ := mem_image.mp b
    have y := (mem_filter.mp v).2
    rw [Paper.transform_eq] at y
    have z : ∃ i, e = Sum.inl (Sum.inl i) := by
      by_contra! t
      exact y (h e t)
    obtain ⟨i,rfl⟩ := z
    exact ⟨i,by simp [key_rim,ends]⟩

omit [MeasurableSingletonClass G] in
theorem on_rotate (k : Edge n) (h : OnCycle σ X D) : OnCycle (rotateBy σ k) X D := by
  intro e a
  obtain ⟨i,rfl⟩ := h e a
  refine ⟨i-k,?_⟩
  change _ = ({σ (i-k+k),σ (after n (i-k)+k)} : Finset (Edge n))
  rw [sub_add_cancel,finRotate_succ_apply,finRotate_succ_apply,add_right_comm (i-k),
    sub_add_cancel]

omit [MeasurableSingletonClass G] in
theorem on_reflect (h : OnCycle σ X D) : OnCycle (reflect σ) X D := by
  intro e a
  obtain ⟨i,rfl⟩ := h e a
  refine ⟨i.rev,?_⟩
  rw [reflect_step,Fin.rev_rev,pair_comm]
  change _ = ({σ (after n i.rev.rev),σ i} : Finset (Edge n))
  rw [Fin.rev_rev]

end RingPaper.Renumber
