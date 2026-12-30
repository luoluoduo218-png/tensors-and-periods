import ATG.Fields
import Places.Mass

/-! The two restriction maps for an actual tower of finite Galois
number fields. Finite primes are contracted along rings of integers.
Infinite places are pulled back along the field inclusion. -/
set_option autoImplicit false
noncomputable section
open Finset NumberField Ideal ATG.Cycle.Fine ATG.Cycle.Fine.Fields RimEuler.Cells
open scoped Classical NumberField
namespace RingPaper.PlaceLift

variable (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

theorem fiber_of {q : ℕ} (hq : q.Prime) (I : Ideal (𝓞 K))
    (hi : I.IsPrime) (h : I.LiesOver (rational q)) : I ∈ fiber K q := by
  haveI := maximal hq
  change I ∈ (↑(fiber K q) : Set _)
  rw [fiber,if_pos hq,coe_primesOverFinset (nonzero hq)]
  exact ⟨hi,h⟩

def below {q : ℕ} (w : fiber E q) : fiber K q := by
  haveI := (above w).2.1
  haveI := (above w).2.2
  refine ⟨w.val.under (𝓞 K),fiber_of K (above w).1 _ (IsPrime.under _ _) ⟨?_⟩⟩
  rw [under_under]
  exact over_def _ _

theorem below_surj {q : ℕ} : Function.Surjective (below K E (q:=q)) := by
  intro v
  haveI := (above v).2.1
  haveI := (above v).2.2
  have e : Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) ⊥ ≤ v.val := by
    rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le
  obtain ⟨I,_,hi,h⟩ := exists_ideal_over_prime_of_isIntegral v.val _ e
  haveI : I.LiesOver v.val := ⟨h.symm⟩
  exact ⟨⟨I,fiber_of E (above v).1 I hi (LiesOver.trans I v.val _)⟩,Subtype.ext h⟩

variable [IsGalois ℚ K] [IsGalois ℚ E]

def restrict : Gal E →* Gal K := AlgEquiv.restrictNormalHom K

theorem restrict_surj : Function.Surjective (restrict K E) :=
  AlgEquiv.restrictNormalHom_surjective E

omit [IsGalois ℚ E] in
theorem restrict_apply (σ : Gal E) (x : K) :
    algebraMap K E ((restrict K E σ) x) = σ (algebraMap K E x) :=
  AlgEquiv.restrictNormal_commutes σ K x

variable [IsTotallyComplex K] [IsTotallyComplex E]

def places : (level E).All → (level K).All :=
  Sum.map (fun w : InfinitePlace E => w.comap (algebraMap K E))
    (fun p => ⟨p.1,below K E p.2⟩)

theorem places_surj : Function.Surjective (places K E) := by
  rintro (v|⟨q,v⟩)
  · obtain ⟨w,e⟩ := InfinitePlace.comap_surjective (K:=E) (k:=K) v
    exact ⟨.inl w,congrArg Sum.inl e⟩
  · obtain ⟨w,e⟩ := below_surj K E v
    exact ⟨.inr ⟨q,w⟩,congrArg (fun z : fiber K q => (Sum.inr ⟨q,z⟩ : (level K).All)) e⟩

theorem finite (v : (level K).All) : (places K E ⁻¹' {v}).Finite := by
  cases v with
  | inl v =>
    refine (Set.finite_range (fun w : InfinitePlace E => Sum.inl w : InfinitePlace E → (level E).All)).subset ?_
    rintro (w|p) e
    · exact ⟨w,rfl⟩
    · cases (show places K E (.inr p) = .inl v from e)
  | inr p =>
    obtain ⟨q,v⟩ := p
    refine (Set.finite_range (fun w : fiber E q => Sum.inr ⟨q,w⟩ : fiber E q → (level E).All)).subset ?_
    rintro (w|⟨r,w⟩) e
    · cases (show places K E (.inl w) = .inr ⟨q,v⟩ from e)
    · have h : r = q := congrArg Sigma.fst (Sum.inr.inj (show places K E (.inr ⟨r,w⟩) =
          .inr ⟨q,v⟩ from e))
      subst r
      exact ⟨w,rfl⟩

def lift : Pole (level K) →ₗ[ℝ] Pole (level E) :=
  up (restrict K E) (restrict_surj K E) (places K E) (finite K E)

theorem lift_injective : Function.Injective (lift K E) :=
  up_injective _ _ _ _ (places_surj K E)

theorem lift_effective (P : Pole (level K)) : Effective (lift K E P) ↔ Effective P :=
  effective_up_iff _ _ _ _ (places_surj K E) P

end RingPaper.PlaceLift
