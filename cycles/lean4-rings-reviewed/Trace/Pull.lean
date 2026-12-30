import Trace.Fees
/-! Precomposition by a permutation reuses the entire actual diagram.
The additive, forest and width laws follow. No assertion of cyclic symmetry
of the Euler characteristic is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber

variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}
variable {D : Spectrum G Ω}

omit [Fintype G] in
theorem flip_effective {x : Signed G} (h : Analytic.Effective x) :
    Analytic.Effective (flip x) := by
  intro g t
  rw [flip_apply]
  exact mul_nonneg (Real.exp_pos _).le (h _ _)

theorem flip_switch {x u : Signed G} (h : Switch D x u) : Switch D (flip x) (flip u) := by
  obtain ⟨a,b,ha,hb,ea,eb,rfl⟩ := h
  refine ⟨flip a,flip b,flip_effective ha,flip_effective hb,?_,?_,flip_add a b⟩
  · funext z
    rw [fourier_flip,fourier_flip,ea]
  · funext z
    rw [Pi.neg_apply,fourier_flip,fourier_flip,eb,Pi.neg_apply,Matrix.conjTranspose_neg]

theorem flip_allowance {x u : Signed G} (h : Allowance D x u) :
    Allowance D (flip x) (flip u) := by
  obtain ⟨l,r,a,b,t,rfl⟩ := h
  refine ⟨flip l,flip r,flip_switch a,flip_switch b,?_,flip_add l r⟩
  intro g s
  rw [flip_apply,flip_apply,mul_pos_iff_of_pos_left (Real.exp_pos _),
    mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact t _ _

def pull (W : Cells.Diagram n L) : Cells.Diagram n L where
  C := W.C
  len := W.len
  Big := W.Big
  embed := W.embed
  R X := W.R (relabel σ X)
  finite X := W.finite (relabel σ X)
  up h := W.up (relabel_le σ h)
  ident X := W.ident (relabel σ X)
  comp a b := W.comp (relabel_le σ a) (relabel_le σ b)
  amplitude X := W.amplitude (relabel σ X)
  single h v := W.single (relabel_le σ h) (relabel_single σ v)

variable (W : Cells.Diagram n L) (X : Divisor n L)

theorem pull_term : termAt (pull σ W) X = termAt W (relabel σ X) := rfl
theorem pull_chi : chi (pull σ W) X = chi W (relabel σ X) := rfl

theorem pull_lambda : lambda (pull σ W) = lambda W := by
  change W.len.val ((finiteH W (relabel σ (Cells.reference n L))) 0).small = _
  rw [relabel_reference]
  rfl

theorem pull_complex :
    (pull σ.symm W).R (relabel σ X) = W.R X := by
  change W.R (relabel σ.symm (relabel σ X)) = _
  rw [relabel_inv]

theorem pull_identity : termAt (pull σ.symm W) (relabel σ X) = termAt W X := by
  rw [pull_term,relabel_inv]

theorem pull_slot (i : Edge n) (P : Pole L) (p : Cells.Effective P) :
    slot (pull σ W) X i P p = slot W (relabel σ X) (σ.symm i) P p := by
  change mappingCone (W.up (relabel_le σ (positive X i P p))) = _
  generalize_proofs h
  have a (Y : Divisor n L) (e : Y = Cells.increase (relabel σ X) (σ.symm i) P)
      (q : LEq (relabel σ X) Y) :
      mappingCone (W.up q) = slot W (relabel σ X) (σ.symm i) P p := by
    subst Y
    rfl
  exact a _ (relabel_increase σ X i P) _

omit [Fintype G] in
theorem relabel_unchanged (i : Edge n) {Y : Divisor n L} (a : unchanged X i Y) :
    unchanged (relabel σ X) (σ.symm i) (relabel σ Y) := by
  refine ⟨by simp only [relabel,Equiv.apply_symm_apply,a.1],?_⟩
  intro e h
  have p : i ∈ key (labels σ e) := by
    rw [key_labels]
    exact mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩
  simp only [relabel,profiles_apply,a.2 _ p]

variable [MeasurableSpace G] [MeasurableSingletonClass G] {W}

theorem pull_forest (h : ForestLaw W D) : ForestLaw (pull σ W) D := by
  intro Y a
  rw [pull_term,pull_lambda,← poly_full σ Y D]
  apply h
  rw [graph_image]
  exact acyclic_to_image _ _ a

theorem pull_effective (h : EffectiveLaw W D) : EffectiveLaw (pull σ W) D := by
  intro Y i P p g
  simp only [pull_term,pull_lambda,relabel_increase]
  rw [← poly_erase σ Y D i]
  exact h _ _ _ p (erasable_relabel σ Y D i g)

theorem pull_wide (h : WideLaw W D) : WideLaw (pull σ W) D := by
  intro Y s a b
  refine h (relabel σ Y) (profiles σ s) ?_ ?_
  · intro e
    simp only [relabel,profiles_apply]
    split
    · exact a _
    · exact flip_allowance (a _)
  · intro i
    rw [fees_profiles,widths_relabel]
    exact b _

theorem pull_slots (h : SlotLaw W D) : SlotLaw (pull σ W) D := by
  intro Y i P p
  obtain ⟨r,t⟩ := h (relabel σ Y) (σ.symm i) P p
  refine ⟨r,?_⟩
  intro Z a b
  rw [pull_slot,← poly_erase σ Z D i]
  exact t _ (relabel_unchanged σ Y i a) (erasable_relabel σ Z D i b)

end RingPaper.Renumber
