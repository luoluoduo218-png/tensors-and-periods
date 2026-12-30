import Axis.CellMass

/-! Vol. I, L1069–1097. Pullback across a level map is precomposition
on genuine pole functions. On time cells it preserves the same half-open
interval. On place cells it uses the entire finite fibre. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle.Fine RimEuler.Cells RimEuler.AllPairs
open scoped Classical
namespace RingPaper.PlaceLift

variable {G H J : Type} [Group G] [Group H] [Group J]
    {L : Level G} {L' : Level H} {L'' : Level J}
    (π : H →* G) (hπ : Function.Surjective π) (f : L'.All → L.All)

def point : Point L' → Point L := Sum.map f (fun p => (p.1,π p.2))

variable [Fintype H] (hf : ∀ v, (f ⁻¹' {v}).Finite)

def placeAtoms (v : L.All) : Pole L' :=
  ∑ w ∈ (hf v).toFinset, atom (.place w)

def timeAtoms (a b : ℝ) (lt : a < b) (g : G) : Pole L' :=
  ∑ h ∈ univ.filter (fun h => π h = g), atom (.time a b lt h)

omit [Fintype H] in
theorem place_eval (v : L.All) :
    indicator (.place v) ∘ point π f = (placeAtoms f hf v).val := by
  funext p
  rw [placeAtoms,Submodule.coe_sum,Finset.sum_apply]
  rcases p with w | ⟨t,h⟩ <;>
    simp [atom,indicator,point,Finset.sum_ite_eq,Set.Finite.mem_toFinset]

theorem time_eval (a b : ℝ) (lt : a < b) (g : G) :
    indicator (.time a b lt g) ∘ point π f = (timeAtoms (L':=L') π a b lt g).val := by
  funext p
  rw [timeAtoms,Submodule.coe_sum,Finset.sum_apply]
  rcases p with w | ⟨t,h⟩ <;>
    simp [atom,indicator,point,Finset.sum_ite_eq]

include hf in
theorem mem (P : Pole L) : P.val ∘ point π f ∈ poles L' := by
  rcases P with ⟨p,hp⟩
  unfold poles at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c,rfl⟩ := h
    cases c with
    | place v => exact (place_eval π f hf v).symm ▸ (placeAtoms f hf v).property
    | time a b lt g => exact (time_eval π f a b lt g).symm ▸ (timeAtoms (L':=L') π a b lt g).property
  | zero => exact (poles L').zero_mem
  | add _ _ _ _ i j => exact (poles L').add_mem i j
  | smul a _ _ i => exact (poles L').smul_mem a i

def up (π : H →* G) (_hπ : Function.Surjective π)
    (f : L'.All → L.All) (hf : ∀ v, (f ⁻¹' {v}).Finite) :
    Pole L →ₗ[ℝ] Pole L' where
  toFun P := ⟨P.val ∘ point π f,mem π f hf P⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem up_apply (P : Pole L) (p : Point L') :
    (up π hπ f hf P).val p = P.val (point π f p) := rfl

theorem effective_up {P : Pole L} (hP : Effective P) :
    Effective (up π hπ f hf P) := fun p => hP (point π f p)

theorem up_place (v : L.All) :
    up π hπ f hf (atom (.place v)) = placeAtoms f hf v :=
  Subtype.ext (place_eval π f hf v)

theorem up_time (a b : ℝ) (lt : a < b) (g : G) :
    up π hπ f hf (atom (.time a b lt g)) = timeAtoms π a b lt g :=
  Subtype.ext (time_eval π f a b lt g)

omit [Fintype H] in
include hπ in
theorem point_surj (sf : Function.Surjective f) : Function.Surjective (point π f) := by
  rintro (v|⟨t,g⟩)
  · obtain ⟨w,rfl⟩ := sf v
    exact ⟨.inl w,rfl⟩
  · obtain ⟨h,rfl⟩ := hπ g
    exact ⟨.inr (t,h),rfl⟩

theorem effective_up_iff (sf : Function.Surjective f) (P : Pole L) :
    Effective (up π hπ f hf P) ↔ Effective P := by
  refine ⟨?_,effective_up π hπ f hf⟩
  intro h p
  obtain ⟨q,rfl⟩ := point_surj π hπ f sf p
  exact h q

theorem up_injective (sf : Function.Surjective f) :
    Function.Injective (up π hπ f hf) := by
  intro P Q h
  apply Subtype.ext
  funext p
  obtain ⟨q,rfl⟩ := point_surj π hπ f sf p
  exact congrArg (fun Y : Pole L' => Y.val q) h

theorem up_id [Fintype G] :
    up (MonoidHom.id G) Function.surjective_id (id : L.All → L.All)
      (fun v => Set.finite_singleton v) = LinearMap.id := by
  ext P p
  cases p <;> rfl

variable [Fintype J] (ρ : J →* H) (hρ : Function.Surjective ρ)
    (k : L''.All → L'.All) (hk : ∀ w, (k ⁻¹' {w}).Finite)

omit [Fintype H] [Fintype J] in
include hf hk in
theorem finite_comp (v : L.All) : ((f ∘ k) ⁻¹' {v}).Finite :=
  (hf v).preimage' (fun w _ => hk w)

theorem up_comp :
    (up ρ hρ k hk).comp (up π hπ f hf) =
      up (π.comp ρ) (hπ.comp hρ) (f ∘ k) (finite_comp f hf k hk) := by
  ext P p
  cases p <;> rfl

end RingPaper.PlaceLift
