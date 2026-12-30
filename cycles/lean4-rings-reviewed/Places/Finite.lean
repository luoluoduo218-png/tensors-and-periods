import Places.Fields

/-! Finite places. Multiplication in the two local degree factors
is used before summing over a fibre, including at ramified primes. -/
set_option autoImplicit false
noncomputable section
open Finset NumberField Ideal ATG.Cycle.Fine ATG.Cycle.Fine.Fields
open scoped Classical NumberField
namespace RingPaper.PlaceLift

variable (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
    {q : ℕ}

theorem not_bot (v : fiber K q) : v.val ≠ ⊥ := by
  haveI := (above v).2.2
  intro e
  apply nonzero (above v).1
  rw [over_def v.val (rational q),e]
  exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)

theorem degree_tower (v : fiber K q) (w : fiber E q) (h : w.val.LiesOver v.val) :
    localDegree w = localDegree v *
      (ramificationIdx (algebraMap (𝓞 K) (𝓞 E)) v.val w.val * v.val.inertiaDeg w.val) := by
  haveI := (above v).2.1
  haveI := (above w).2.1
  haveI := (above v).2.2
  haveI := maximal (above v).1
  haveI := (above v).2.1.isMaximal (not_bot K v)
  have e := ramificationIdx_algebra_tower (p:=rational q) (P:=v.val) (Q:=w.val)
    (map_ne_bot_of_ne_bot (not_bot K v))
    (map_ne_bot_of_ne_bot (nonzero (above v).1)) (map_le_iff_le_comap.mpr h.over.le)
  rw [localDegree,localDegree,e,inertiaDeg_algebra_tower (rational q) v.val w.val]
  ring

theorem upper_prime (v : fiber K q) (I : Ideal (𝓞 E))
    (hi : I ∈ primesOverFinset v.val (𝓞 E)) : I.IsPrime ∧ I.LiesOver v.val := by
  haveI := (above v).2.1.isMaximal (not_bot K v)
  have h : I ∈ (↑(primesOverFinset v.val (𝓞 E)) : Set _) := hi
  rw [coe_primesOverFinset (not_bot K v)] at h
  exact h

def raisePrime (v : fiber K q) (I : Ideal (𝓞 E))
    (hi : I ∈ primesOverFinset v.val (𝓞 E)) : fiber E q := by
  haveI := (above v).2.2
  haveI := (upper_prime K E v I hi).2
  exact ⟨I,fiber_of E (above v).1 I (upper_prime K E v I hi).1 (LiesOver.trans I v.val _)⟩

theorem below_raisePrime (v : fiber K q) (I : Ideal (𝓞 E))
    (hi : I ∈ primesOverFinset v.val (𝓞 E)) : below K E (raisePrime K E v I hi) = v :=
  Subtype.ext (upper_prime K E v I hi).2.over.symm

theorem upper_of_below (v : fiber K q) (w : fiber E q) (e : below K E w = v) :
    w.val ∈ primesOverFinset v.val (𝓞 E) := by
  haveI := (above v).2.1.isMaximal (not_bot K v)
  change w.val ∈ (↑(primesOverFinset v.val (𝓞 E)) : Set _)
  rw [coe_primesOverFinset (not_bot K v)]
  exact ⟨(above w).2.1,⟨congrArg Subtype.val e.symm⟩⟩

variable [IsGalois ℚ K] [IsGalois ℚ E] [IsTotallyComplex K] [IsTotallyComplex E]

def degree : (level K).All → ℕ :=
  Sum.elim InfinitePlace.mult (fun p => localDegree p.2)

theorem finite_degree (v : fiber K q) :
    ∑ w ∈ (finite K E (.inr ⟨q,v⟩)).toFinset, degree E w =
      localDegree v * Module.finrank K E := by
  haveI := (above v).2.1.isMaximal (not_bot K v)
  rw [← Ideal.sum_ramification_inertia (𝓞 E) v.val K E (not_bot K v),mul_sum]
  symm
  refine Finset.sum_bij (fun I hi => Sum.inr ⟨q,raisePrime K E v I hi⟩) ?_ ?_ ?_ ?_
  · intro I hi
    rw [Set.Finite.mem_toFinset]
    change (Sum.inr ⟨q,below K E (raisePrime K E v I hi)⟩ : (level K).All) = .inr ⟨q,v⟩
    rw [below_raisePrime]
  · intro I hI J hJ eq
    have e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2
    exact congrArg Subtype.val e
  · rintro (w|⟨r,w⟩) h
    · rw [Set.Finite.mem_toFinset] at h
      cases (show places K E (.inl w) = .inr ⟨q,v⟩ from h)
    rw [Set.Finite.mem_toFinset] at h
    have e : (⟨r,below K E w⟩ : Σ p, fiber K p) = ⟨q,v⟩ :=
      Sum.inr.inj (show places K E (.inr ⟨r,w⟩) = .inr ⟨q,v⟩ from h)
    obtain rfl := (Sigma.mk.inj e).1
    exact ⟨w.val,upper_of_below K E v w (eq_of_heq (Sigma.mk.inj e).2),rfl⟩
  · intro I hi
    exact (degree_tower K E v (raisePrime K E v I hi) (upper_prime K E v I hi).2).symm

end RingPaper.PlaceLift
