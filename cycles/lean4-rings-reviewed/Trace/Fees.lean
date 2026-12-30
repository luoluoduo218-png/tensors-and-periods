import Trace.Image
import Axis.CellWide

/-! All-pair fees, widths, active graph and matching polynomial under
axis permutations. Zero packets need not have vanishing masses. -/
set_option autoImplicit false
noncomputable section
open Finset SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.AllPairs RimEuler.Cells
namespace RingPaper.Renumber

variable {n : ℕ} (σ : Equiv.Perm (Edge n))
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G}
variable (X : Divisor n L) (D : Spectrum G Ω)

theorem flip_fourier_zero (a : Signed G) :
    D.fourier (flip a) = 0 ↔ D.fourier a = 0 := by
  have z (b : Signed G) (h : D.fourier b = 0) : D.fourier (flip b) = 0 := by
    funext k
    simp [fourier_flip,h]
  exact ⟨fun h => by simpa only [flip_flip] using z _ h,z _⟩

theorem active_relabel (e : Label n) :
    D.fourier ((relabel σ X).profile e) = 0 ↔ D.fourier (X.profile (labels σ e)) = 0 := by
  simp only [relabel,profiles_apply]
  split
  · rfl
  · exact flip_fourier_zero D _

variable [MeasurableSpace G] [MeasurableSingletonClass G]

theorem graph_relabel :
    (graph (relabel σ X) D).image (image σ) = graph X D := by
  classical
  ext p
  simp only [graph,mem_image,mem_filter,mem_univ,true_and,Paper.transform_eq,Ne]
  constructor
  · rintro ⟨s,⟨e,h,rfl⟩,rfl⟩
    exact ⟨labels σ e,mt (active_relabel σ X D e).mpr h,key_labels σ e⟩
  · rintro ⟨e,h,rfl⟩
    obtain ⟨f,rfl⟩ := (labels σ).surjective e
    exact ⟨key f,⟨f,mt (active_relabel σ X D f).mp h,rfl⟩,(key_labels σ f).symm⟩

theorem graph_image :
    graph (relabel σ X) D = (graph X D).image (image σ.symm) := by
  rw [← graph_relabel σ X D,unimage]

theorem erasable_relabel (i : Edge n) (h : Erasable X i D) :
    Erasable (relabel σ X) (σ.symm i) D := by
  unfold Erasable at *
  rw [← Graph.deleting] at h ⊢
  have a := acyclic_to_image σ.symm _ h
  rw [← subgraph_image,image_erase σ.symm.injective,image_univ_equiv,← graph_image] at a
  exact a

theorem fees_profiles (F : Label n → Signed G) (i : Edge n) :
    fees (profiles σ F) i = fees F (σ i) := by
  apply Fintype.sum_equiv (labels σ)
  intro e
  rw [profiles_apply]
  rcases lt_or_gt_of_ne (σ.injective.ne (forward e).ne) with h|h
  · have a : ordered (labels σ e) = (_,_) := ascending h
    simp only [if_pos h,a,σ.injective.eq_iff]
  · have a : ordered (labels σ e) = (_,_) := descending h
    simp only [if_neg (not_lt_of_ge h.le),a,σ.injective.eq_iff,
      (flip_masses _).1,(flip_masses _).2]
    rw [add_comm]

theorem widths_relabel (i : Edge n) :
    widthsOf (relabel σ X) i = widthsOf X (σ i) := by
  simp only [widthsOf,relabel,fees_profiles]

theorem energy_relabel (p : Finset (Edge n)) :
    energy (relabel σ X) D p = energy X D (p.image σ) := by
  apply Fintype.sum_equiv (labels σ)
  intro e
  simp only [relabel,profiles_apply,key_labels,image_inj σ.injective]
  split_ifs <;> simp only [flip_cost]

theorem poly_relabel (A : Finset (Edge n)) :
    poly (relabel σ X) D A = poly X D (A.image σ) := by
  rw [poly,poly,← graph_relabel σ X D,sum_image_graph]
  rw [show widthsOf (relabel σ X) = widthsOf X ∘ σ from funext (widths_relabel σ X),
      show energy (relabel σ X) D = energy X D ∘ image σ from funext (energy_relabel σ X D)]

theorem poly_full : poly (relabel σ X) D univ = poly X D univ := by
  rw [poly_relabel,image_univ_equiv]

theorem poly_erase (i : Edge n) :
    poly (relabel σ X) D (univ.erase (σ.symm i)) = poly X D (univ.erase i) := by
  rw [poly_relabel,image_erase σ.injective,image_univ_equiv,Equiv.apply_symm_apply]

end RingPaper.Renumber
