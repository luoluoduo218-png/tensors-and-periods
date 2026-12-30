import Mathlib.FieldTheory.Finite.GaloisField
import ATG.Fields

/-! The denominator e in int:cost. Compare orbit-stabilizer and the
residual Galois exact sequence over the actual prime ideal. -/
set_option autoImplicit false
noncomputable section
open NumberField Ideal Finset
open scoped NumberField Pointwise
namespace ATG.Cycle.Fine.Fields
attribute [local instance] action invariant Ideal.Quotient.field
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {q : ℕ}
variable (v : fiber K q)
abbrev decomposition := MulAction.stabilizer (Gal K) v.val

theorem fixed {g : Gal K} (h : ∀ x : 𝓞 K, g • x ∈ v.val ↔ x ∈ v.val) :
    g ∈ decomposition v := by
  change g • v.val = v.val
  ext x
  rw [Ideal.pointwise_smul_eq_comap,Ideal.mem_comap]
  exact (h (g⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

theorem inertia_le : inertia v ≤ decomposition v := by
  intro g hg
  apply fixed
  intro x
  have h : g • x - x ∈ v.val := hg x
  constructor
  · intro a
    simpa using v.val.sub_mem a h
  · intro a
    simpa using v.val.add_mem h a

theorem frob_fixed {g : Gal K} (h : IsArithFrobAt ℤ g v.val) :
    g ∈ decomposition v := by
  apply fixed
  intro x
  haveI := (above v).2.2
  have eq : Nat.card (ℤ ⧸ v.val.under ℤ) = q := by
    rw [← over_def v.val (rational q)]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv).trans (Nat.card_zmod q)
  have e := h x
  rw [eq] at e
  constructor
  · intro a
    apply (above v).2.1.mem_of_pow_mem (n:=q)
    exact sub_sub_cancel (g • x) (x^q) ▸ v.val.sub_mem a e
  · intro a
    have b := v.val.pow_mem_of_mem a q (above v).1.pos
    exact sub_add_cancel (g • x) (x^q) ▸ v.val.add_mem e b

theorem dec_card : Nat.card (decomposition v) = localDegree v := by
  haveI := (above v).2.1
  haveI := (above v).2.2
  haveI := maximal (above v).1
  let w : primesOver (rational q) (𝓞 K) := ⟨v.val,(above v).2⟩
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (Gal K) w)
  have e : MulAction.stabilizer (Gal K) w = decomposition v := by
    ext g
    exact Subtype.ext_iff
  rw [Nat.card_prod,MulAction.orbit_eq_univ,Nat.card_congr (Equiv.Set.univ _),e,
    Nat.card_eq_fintype_card (α:=Gal K),IsGalois.card_aut_eq_finrank] at h
  have p := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (nonzero (above v).1) (𝓞 K) ℚ K
  rw [ramificationIdxIn_eq_ramificationIdx _ v.val ℚ K,
    inertiaDegIn_eq_inertiaDeg _ v.val ℚ K,Set.ncard_def] at p
  have nn : 0 < Nat.card (primesOver (rational q) (𝓞 K)) :=
    Nat.pos_of_ne_zero (fun a => by
      rw [a,zero_mul] at h
      exact (Module.finrank_pos (R:=ℚ) (M:=K)).ne h)
  exact Nat.eq_of_mul_eq_mul_left nn (h.trans p.symm)

theorem order_inertia : Nat.card (inertia v) =
    ramificationIdx (algebraMap ℤ (𝓞 K)) (rational q) v.val := by
  haveI := (above v).2.1
  haveI := (above v).2.2
  haveI := maximal (above v).1
  haveI := residual v
  haveI : v.val.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (Finite.isField_of_domain (𝓞 K ⧸ v.val))
  let f := Ideal.Quotient.stabilizerHom v.val (rational q) (Gal K)
  have sur : Function.Surjective f := Ideal.Quotient.stabilizerHom_surjective _ _ _
  have iff (g : decomposition v) : g ∈ f.ker ↔ g.val ∈ inertia v := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h x
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h (Ideal.Quotient.mk v.val x))
    · intro h
      apply AlgEquiv.ext
      intro x
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq.mpr (h t)
  let E : ↥f.ker ≃ ↥(inertia v) := {
    toFun := fun g => ⟨g.val.val,(iff g.val).mp g.property⟩
    invFun := fun g => ⟨⟨g.val,inertia_le v g.property⟩,(iff _).mpr g.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=f.ker))
  rw [Nat.card_prod,Nat.card_congr E,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f sur).toEquiv] at h
  have a : Nat.card ((𝓞 K ⧸ v.val) ≃ₐ[ℤ ⧸ rational q] (𝓞 K ⧸ v.val)) =
      (rational q).inertiaDeg v.val := by
    rw [inertiaDeg_algebraMap,Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  rw [a,dec_card,localDegree,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (inertiaDeg_pos (rational q) v.val) h.symm

/-- Changing the lift has no effect after *any* integral power,
including the negative powers used for a closing cut. -/
theorem power_coset {σ : Gal K} (hs : IsArithFrobAt ℤ σ v.val) (m : ℤ) (g : Gal K) :
    g * (σ ^ m)⁻¹ ∈ inertia v ↔ g * ((frob v) ^ m)⁻¹ ∈ inertia v := by
  haveI := (above v).2.1
  haveI := (above v).2.2
  let f := Ideal.Quotient.stabilizerHom v.val (rational q) (Gal K)
  let a : decomposition v := ⟨σ,frob_fixed v hs⟩
  let b : decomposition v := ⟨frob v,frob_fixed v (frob_spec v)⟩
  have h : f a = f b := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
    have p := v.val.sub_mem (hs t) (frob_spec v t)
    rw [sub_sub_sub_cancel_right] at p
    exact Ideal.Quotient.eq.mpr p
  have r : f (a^m * (b^m)⁻¹) = 1 := by rw [map_mul,map_inv,map_zpow,map_zpow,h,mul_inv_cancel]
  have u : σ^m * (frob v ^ m)⁻¹ ∈ inertia v := by
    intro t
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun r (Ideal.Quotient.mk v.val t))
  constructor
  · intro p
    simpa [mul_assoc] using (inertia v).mul_mem p u
  · intro p
    simpa [mul_assoc] using (inertia v).mul_mem p ((inertia v).inv_mem u)

end ATG.Cycle.Fine.Fields
