import ATG.Artin

/-! The lower-numbering conductor is a finite sum in both indices.
This prevents a divergent tsum from being read as a zero conductor. -/
set_option autoImplicit false
noncomputable section
open NumberField Ideal Finset IsDedekindDomain
open scoped NumberField Classical
namespace ATG.Cycle.Fine.Fields
attribute [local instance] action invariant
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {J : Type} [Fintype J]

def chosenPlace (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q : Nat.Primes) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := (chosenPrime K q).val
  isPrime := (above (chosenPrime K q)).2.1
  ne_bot := by
    haveI := (above (chosenPrime K q)).2.2
    intro e
    apply nonzero q.property
    rw [over_def (chosenPrime K q).val (rational q.val),e]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))

theorem chosen_inj : Function.Injective (chosenPlace K) := by
  let p (v : HeightOneSpectrum (𝓞 K)) := Nat.card (ℤ ⧸ v.asIdeal.under ℤ)
  have r (q : Nat.Primes) : p (chosenPlace K q) = q.val := by
    haveI := (above (chosenPrime K q)).2.2
    change Nat.card (ℤ ⧸ (chosenPrime K q).val.under ℤ) = _
    rw [← over_def _ (rational q.val)]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q.val).toEquiv).trans (Nat.card_zmod _)
  exact fun q t e => Subtype.ext ((r q).symm.trans ((congrArg p e).trans (r t)))

theorem ramified (g : {g : Gal K // g ≠ 1}) :
    {q : Nat.Primes | g.val ∈ inertia (chosenPrime K q)}.Finite := by
  have ex : ∃ x : 𝓞 K, g.val • x - x ≠ 0 := by
    by_contra! h
    apply g.property
    apply (galRestrict ℤ ℚ K (𝓞 K)).injective
    rw [map_one]
    exact AlgEquiv.ext (fun x => sub_eq_zero.mp (h x))
  obtain ⟨x,hx⟩ := ex
  have f := Ideal.finite_factors (I := Ideal.span {g.val • x - x})
    (fun e => hx (Ideal.span_singleton_eq_bot.mp e))
  apply (f.preimage (chosen_inj (K:=K)).injOn).subset
  intro q hq
  change g.val ∈ inertia (chosenPrime K q) at hq
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hq x))

namespace Models
variable (U : Models K J)

theorem local_witness (j : J) (q : Nat.Primes) (m : ℕ) (e : U.localExponent j q m ≠ 0) :
    ∃ g : {g : Gal K // g ≠ 1}, lower q m g.val := by
  by_contra! h
  apply e
  unfold localExponent
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro g hg
  have eq : g = 1 := by
    by_contra ne
    exact h ⟨g,ne⟩ (mem_filter.mp hg).2
  simp [eq,Matrix.trace_one]

theorem localFinite (j : J) (q : Nat.Primes) :
    (Function.support (U.localExponent j q)).Finite := by
  let v := chosenPrime K q
  haveI (g : {g : Gal K // g ≠ 1}) : Finite (jumps v g.val) := finite_jumps v g.val g.property
  let T (g : {g : Gal K // g ≠ 1}) := Set.range fun n : jumps v g.val => n.val + 1
  apply ((Set.finite_iUnion (f:=T) (fun _ => Set.finite_range _)).insert 0).subset
  intro m h
  cases m with
  | zero => exact Set.mem_insert _ _
  | succ m =>
    obtain ⟨g,k⟩ := U.local_witness j q _ h
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨g,⟨m,k⟩,rfl⟩)

theorem conductorFinite (j : J) : (Function.support (U.conductorTerm j)).Finite := by
  apply (Set.finite_iUnion (ramified (K:=K))).subset
  intro q h
  by_contra ne
  apply h
  have w (m) : U.localExponent j q m = 0 := by
    by_contra e
    obtain ⟨g,k⟩ := U.local_witness j q m e
    apply ne
    refine Set.mem_iUnion.mpr ⟨g,?_⟩
    change g.val ∈ inertia (chosenPrime K q)
    intro x
    have u := Ideal.pow_le_pow_right (I:=(chosenPrime K q).val) (Nat.succ_pos m) (k x)
    simpa using u
  simp [conductorTerm,w]

end Models
end ATG.Cycle.Fine.Fields
