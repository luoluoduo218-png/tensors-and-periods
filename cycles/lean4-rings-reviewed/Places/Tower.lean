import Places.Arch

/-! Composition on towers uses the actual inclusions for both
Galois groups and places. The common ambient field need not be chosen. -/
set_option autoImplicit false
noncomputable section
open NumberField Ideal ATG.Cycle.Fine ATG.Cycle.Fine.Fields RimEuler.Cells
open scoped NumberField
namespace RingPaper.PlaceLift

variable (K E F : Type) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField E] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]

theorem below_comp {q : ℕ} (w : fiber F q) :
    below K E (below E F w) = below K F w :=
  Subtype.ext (under_under (A:=𝓞 K) (B:=𝓞 E) w.val)

variable [IsGalois ℚ K] [IsGalois ℚ E]

theorem restrict_id : restrict K K = MonoidHom.id (Gal K) := by
  ext σ x
  simpa using restrict_apply K K σ x

theorem restrict_comp : (restrict K E).comp (restrict E F) = restrict K F := by
  ext σ x
  apply (algebraMap K F).injective
  change algebraMap K F (restrict K E (restrict E F σ) x) = algebraMap K F (restrict K F σ x)
  rw [restrict_apply K F, IsScalarTower.algebraMap_apply K E F,restrict_apply,
    restrict_apply,← IsScalarTower.algebraMap_apply K E F]

variable [IsGalois ℚ F] [IsTotallyComplex K] [IsTotallyComplex E] [IsTotallyComplex F]

theorem places_comp : places K E ∘ places E F = places K F := by
  funext w
  rcases w with w | ⟨q,w⟩
  · change Sum.inl ((w.comap (algebraMap E F)).comap (algebraMap K E)) =
      (Sum.inl (w.comap (algebraMap K F)) : (level K).All)
    rw [IsScalarTower.algebraMap_eq K E F,InfinitePlace.comap_comp]
  · change (Sum.inr ⟨q,below K E (below E F w)⟩ : (level K).All) = .inr ⟨q,below K F w⟩
    rw [below_comp]

theorem lift_comp : (lift E F).comp (lift K E) = lift K F := by
  ext P p
  change P.val (point (restrict K E) (places K E) (point (restrict E F) (places E F) p)) =
    P.val (point (restrict K F) (places K F) p)
  rw [← places_comp K E F,← restrict_comp K E F]
  cases p <;> rfl

theorem places_id : places K K = id := by
  funext w
  rcases w with w | ⟨q,w⟩
  · change Sum.inl (w.comap (algebraMap K K)) = (Sum.inl w : (level K).All)
    simp [InfinitePlace.comap_id]
  · have h : below K K w = w := by
      apply Subtype.ext
      change Ideal.comap (algebraMap (𝓞 K) (𝓞 K)) w.val = w.val
      ext x
      simp
    change (Sum.inr ⟨q,below K K w⟩ : (level K).All) = .inr ⟨q,w⟩
    rw [h]

theorem lift_id : lift K K = LinearMap.id := by
  ext P p
  change P.val (point (restrict K K) (places K K) p) = P.val p
  rw [restrict_id,places_id]
  cases p <;> rfl

end RingPaper.PlaceLift
