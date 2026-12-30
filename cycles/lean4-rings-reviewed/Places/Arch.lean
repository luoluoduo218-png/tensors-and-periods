import Places.Finite

/-! At infinity the base is totally complex. The stabilizer of an
infinite place in the relative Galois group therefore has order one. -/
set_option autoImplicit false
noncomputable section
open Finset NumberField ATG.Cycle.Fine ATG.Cycle.Fine.Fields RimEuler.Cells RimEuler.AllPairs
open scoped Classical
namespace RingPaper.PlaceLift

variable (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois ℚ E] [IsTotallyComplex K]

theorem arch_card (v : InfinitePlace K) :
    (univ.filter (fun w : InfinitePlace E => w.comap (algebraMap K E) = v)).card =
      Module.finrank K E := by
  haveI := IsGalois.tower_top_of_isGalois ℚ K E
  obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K:=E) (k:=K) v
  have u : InfinitePlace.IsUnramified K w :=
    InfinitePlace.isUnramified_iff.mpr (Or.inr (IsTotallyComplex.isComplex _))
  have c : Nat.card (MulAction.stabilizer (E ≃ₐ[K] E) w) = 1 := by
    rw [InfinitePlace.card_stabilizer,if_pos u]
  trans (MulAction.orbit (E ≃ₐ[K] E) w).toFinset.card
  · congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,Set.mem_toFinset,InfinitePlace.mem_orbit_iff,eq_comm]
  · rw [Set.toFinset_card,← IsGalois.card_aut_eq_finrank,
      ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group (E ≃ₐ[K] E) w,
      ← Nat.card_eq_fintype_card (α:=MulAction.stabilizer (E ≃ₐ[K] E) w),c,mul_one]

variable [IsGalois ℚ K] [IsTotallyComplex E]

theorem arch_degree (v : InfinitePlace K) :
    ∑ w ∈ (finite K E (.inl v)).toFinset, degree E w =
      v.mult * Module.finrank K E := by
  rw [← arch_card K E v,mul_comm,← smul_eq_mul,← sum_const]
  symm
  refine Finset.sum_bij (fun w _ => Sum.inl w) ?_ ?_ ?_ ?_
  · intro w h
    rw [Set.Finite.mem_toFinset]
    exact congrArg Sum.inl (mem_filter.mp h).2
  · exact fun _ _ _ _ e => Sum.inl.inj e
  · rintro (w|p) h <;> rw [Set.Finite.mem_toFinset] at h
    · exact ⟨w,mem_filter.mpr ⟨mem_univ _,Sum.inl.inj h⟩,rfl⟩
    · cases (show places K E (.inr p) = .inl v from h)
  · intro w _
    exact (InfinitePlace.mult_isComplex ⟨v,IsTotallyComplex.isComplex _⟩).trans
      (InfinitePlace.mult_isComplex ⟨w,IsTotallyComplex.isComplex _⟩).symm

theorem degree_sum (v : (level K).All) :
    ∑ w ∈ (finite K E v).toFinset, degree E w = degree K v * Module.finrank K E := by
  rcases v with v | ⟨q,v⟩
  · exact arch_degree K E v
  · exact finite_degree K E v

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem weight (v : (level K).All) :
    placeWeight (level K) v = (degree K v : ℝ) / Module.finrank ℚ K := by
  cases v <;> rfl

theorem weights (v : (level K).All) :
    ∑ w ∈ (finite K E v).toFinset, placeWeight (level E) w = placeWeight (level K) v := by
  simp_rw [weight]
  rw [← Finset.sum_div,← Nat.cast_sum,degree_sum,← Module.finrank_mul_finrank ℚ K E,
    Nat.cast_mul,Nat.cast_mul]
  have h : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  exact mul_div_mul_right _ _ h

theorem mass_lift (P : Pole (level K)) : mass (lift K E P) = mass P :=
  mass_up _ _ _ _ (weights K E) P

end RingPaper.PlaceLift
