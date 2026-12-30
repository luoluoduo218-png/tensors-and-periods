import Axis.Incidence

/-! A finite undirected graph is a forest exactly when every nonempty
subset of edges has a vertex of degree one. We use this characterization
and prove both sides of its application to the rim. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

def LeafAt (U : Finset (Edge n)) (v : Edge n) :=
  ∃ e ∈ U, v ∈ ends e ∧ ∀ f ∈ U, v ∈ ends f → f = e

def Forest (E : Finset (Edge n)) :=
  ∀ U ⊆ E, U.Nonempty → ∃ v, LeafAt U v

theorem forest_of_miss {E : Finset (Edge n)} {i : Edge n} (h : i ∉ E) : Forest E := by
  intro U sub hU
  obtain ⟨e,he⟩ := hU
  by_contra no
  have onward : ∀ j ∈ U, prev n j ∈ U := by
    intro j hj
    by_contra t
    refine no ⟨j,j,hj,(incident_iff _ _).mpr (.inl rfl),?_⟩
    intro k hk hin
    exact ((incident_iff _ _).mp hin).resolve_right (fun eq => t (eq ▸ hk))
  obtain ⟨k,rfl⟩ := predecessor (n+2) e i
  apply h
  apply sub
  clear h
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact onward _ ih

theorem cycle_not_forest : ¬ Forest (univ : Finset (Edge n)) := by
  intro h
  obtain ⟨v,e,_,_,uniq⟩ := h univ (Subset.rfl) univ_nonempty
  have a := uniq v (mem_univ _) ((incident_iff _ _).mpr (.inl rfl))
  have b := uniq (prev n v) (mem_univ _) ((incident_iff _ _).mpr (.inr rfl))
  exact previous_ne v (b.trans a.symm)

theorem forest_iff (E : Finset (Edge n)) : Forest E ↔ ∃ e, e ∉ E := by
  constructor
  · intro h
    by_contra! no
    have eq : E = univ := eq_univ_of_forall no
    exact cycle_not_forest (eq ▸ h)
  · rintro ⟨_,he⟩
    exact forest_of_miss he

/-- E is the actual packet support. Only both endpoints being active
allows an edge in the induced graph. -/
def induced (A E : Finset (Edge n)) := E.filter fun e => ends e ⊆ A

variable {A E : Finset (Edge n)} {i e : Edge n}

@[simp] theorem induced_all (E : Finset (Edge n)) : induced univ E = E := by
  simp [induced]

theorem induced_erase :
    e ∈ induced (A.erase i) E ↔ e ∈ induced A E ∧ i ∉ ends e := by
  simp only [induced,mem_filter]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨⟨he,h.trans (erase_subset _ _)⟩,fun hi => (mem_erase.mp (h hi)).1 rfl⟩
  · rintro ⟨⟨he,h⟩,hi⟩
    exact ⟨he, fun j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hj),h hj⟩⟩

theorem deleted_forest (A E : Finset (Edge n)) (i : Edge n) :
    Forest (induced (A.erase i) E) :=
  forest_of_miss (i:=i) fun h =>
    (induced_erase.mp h).2 ((incident_iff _ _).mpr (.inl rfl))

theorem star_forest (i : Edge n) (he : ∀ e ∈ E, i ∈ ends e) : Forest E := by
  apply forest_of_miss (i:=after n i)
  intro h
  rcases (incident_iff _ _).mp (he _ h) with same | pair
  · exact next_ne i same
  exact two_ne i (((after n).eq_symm_apply).mp pair)


end RimEuler
