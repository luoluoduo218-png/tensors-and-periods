import Trace.Manuscript
import Ring.Degrees

/-! The source law for arbitrary subsets is stable as well. This transports
the vanishing window and the middle lengths to the original cohomology. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber
attribute [local instance] discrete atoms
variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}
variable {W : Cells.Diagram n L} {D : Spectrum G Ω}

theorem pull_unit (m : UnitObject W) : UnitObject (Renumber.pull σ W) := by
  obtain ⟨A,h,t⟩ := m
  refine ⟨A,h,?_⟩
  change Nonempty (W.embed.obj A ≅ (Hfun W.Big 0).obj (W.R (relabel σ (Cells.reference n L))))
  rw [relabel_reference]
  exact t

theorem pull_degree (X : Divisor n L) (j : ℤ) :
    degreeLength (Renumber.pull σ.symm W) (relabel σ X) j = degreeLength W X j := by
  change degreeLength W (relabel σ.symm (relabel σ X)) j = _
  rw [relabel_inv]

theorem pull_gone (X : Divisor n L) (j : ℤ) :
    Gone (Renumber.pull σ.symm W) (relabel σ X) j ↔ Gone W X j := by
  change Gone W (relabel σ.symm (relabel σ X)) j ↔ _
  rw [relabel_inv]

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem pull_subset (h : SubsetInertia W D) : SubsetInertia (Renumber.pull σ W) D := by
  intro X V s a b
  have eq (e : Label n) : key e ⊆ V.image σ.symm ↔ key (labels σ e) ⊆ V := by
    rw [key_labels,← image_subset_image_iff (f := σ) σ.injective (s:=key e)]
    simp [image_image,Function.comp_def]
  have c (e : Label n) (t : key e ⊆ V.image σ.symm) :
      Allowance D ((relabel σ X).profile e) (profiles σ s e) := by
    simp only [relabel,profiles_apply]
    split
    · exact a _ ((eq e).mp t)
    · exact flip_allowance (a _ ((eq e).mp t))
  have d (e : Label n) (t : ¬key e ⊆ V.image σ.symm) : profiles σ s e = 0 := by
    simp [profiles_apply,b _ (mt (eq e).mpr t),flip_zero]
  have u := h (relabel σ X) (V.image σ.symm) (profiles σ s) c d
  rw [card_image_of_injective _ σ.symm.injective] at u
  constructor
  · intro t
    apply u.1
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [fees_profiles,widths_relabel,Equiv.apply_symm_apply]
    exact t _ hj
  · intro t
    apply u.2
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [fees_profiles,widths_relabel,Equiv.apply_symm_apply]
    exact t _ hj

theorem widths_zero {X : Divisor n L} (z : widthsOf X = 0) : widthsOf (relabel σ X) = 0 := by
  funext i
  rw [widths_relabel,z]
  rfl

theorem window_in_order {X : Divisor n L} (h : SubsetInertia W D)
    (u : OnCycle σ X D) (z : widthsOf X = 0) :
    ∀ j : ℤ, j < ((n+3)/2 : ℕ) ∨ (n:ℤ)+3-((n+3)/2 : ℕ) < j → Gone W X j := by
  intro j hj
  exact (pull_gone σ X j).mp (independent_window (pull_subset σ.symm h)
    ((on_iff σ X D).mp u) (widths_zero σ z) j hj)

variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U}
    {W : Cells.Diagram n (level K)} {X : Divisor n (level K)} {k : ℕ}

/-- The restriction premise is stated only on the new chart. -/
def orderedFrame (Z : ZeroCount F) (e : separatedFormula F) (I : Book2283 F.spectrum)
    (w : SubsetInertia W F.spectrum) (f : ForestLaw W F.spectrum)
    (d : EffectiveLaw W F.spectrum) (o : CutInput σ W X) :
    FrameInput (Renumber.pull σ.symm W) F (other (relabel σ X)) :=
  ⟨e,Z,I,pull_subset _ w,pull_forest _ f,pull_effective _ d,o⟩

variable (a : FrameInput (Renumber.pull σ.symm W) F (other (relabel σ X)))
  (u : OnCycle σ X F.spectrum) (z : widthsOf X = 0)

include a u z

theorem even_in_order (e : n+3 = 2*k) :
    let E := costs F.spectrum (edges σ X)
    (∀ j : ℤ, j ≠ k → Gone W X j) ∧ degreeLength W X k =
      lambda W * (altA E + altB E - (-1:ℝ)^k * correction σ X F.spectrum) := by
  obtain ⟨b,h⟩ := even_length a ((on_iff σ X _).mp u) (widths_zero σ z) e
  refine ⟨fun j p => (pull_gone σ X j).mp (b j p),?_⟩
  rw [pull_lambda,pull_degree,← correction_trace σ X a.count.energy_converges,rim_relabel] at h
  exact h

theorem odd_in_order (e : n+3 = 2*k+1) :
    (∀ j : ℤ, j ≠ k → j ≠ (k:ℤ)+1 → Gone W X j) ∧
    chi W X = -lambda W * correction σ X F.spectrum ∧
    (-1:ℝ)^k * (degreeLength W X k - degreeLength W X ((k:ℤ)+1)) = chi W X := by
  obtain ⟨b,h,t⟩ := odd_length a ((on_iff σ X _).mp u) (widths_zero σ z) e
  rw [pull_lambda,pull_chi,relabel_inv,← correction_trace σ X a.count.energy_converges] at h
  rw [pull_chi,relabel_inv,pull_degree,pull_degree] at t
  exact ⟨fun j p q => (pull_gone σ X j).mp (b j p q),h,t⟩

theorem bounds_in_order (e : n+3 = 2*k)
    {V : Cells.Diagram 1 (level K)} (v : FrameInput V F 0) (hv : 0 < lambda V) :
    let E := costs F.spectrum (edges σ X)
    lambda W * (Real.sqrt (altA E) - Real.sqrt (altB E))^2 ≤ degreeLength W X k ∧
    degreeLength W X k ≤ lambda W * (Real.sqrt (altA E) + Real.sqrt (altB E))^2 := by
  have h := even_bounds a ((on_iff σ X _).mp u) (widths_zero σ z) e v hv
  simp only [pull_lambda,pull_degree,rim_relabel] at h
  exact h

end RingPaper.Renumber
