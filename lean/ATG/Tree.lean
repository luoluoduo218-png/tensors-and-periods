import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Matrix.Rank

/-! The positive direction of §3 for finite rooted trees specified by
successive edge joins. A family index J is a free leg at the root. -/
set_option autoImplicit false
noncomputable section
open Finset Module
namespace ATG.Tree

variable {Y : Type} {k : ℕ}

def embed (Y : Type) : (Y → ℤ) →ₗ[ℤ] (Y → ℚ) where
  toFun f y := f y
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem lattice [Fintype Y] (g : Fin k → Y → ℚ) :
    ∃ r ≤ k, ∃ (u : Fin r → Y → ℤ) (a : Fin r → Fin k → ℚ) (b : Fin r → Fin k → ℚ),
      (∀ i, embed Y (u i) = ∑ j, a i j • g j) ∧
      ∀ (t : Y → ℤ) (c : Fin k → ℚ), embed Y t = ∑ j, c j • g j →
        ∃ d : Fin r → ℤ, t = ∑ i, d i • u i ∧
          ∀ i, (d i : ℚ) = ∑ j, c j * b i j := by
  classical
  let W := Submodule.span ℚ (Set.range g)
  let D := (W.restrictScalars ℤ).comap (embed Y)
  let r := finrank ℤ D
  let B : Basis (Fin r) ℤ D := Module.finBasis ℤ D
  let u : Fin r → Y → ℤ := fun i => B i
  let v : Fin r → Y → ℚ := fun i => embed Y (u i)
  have vin (i) : v i ∈ W := (B i).property
  have inj : Function.Injective (embed Y) := by
    intro a b h
    funext y
    exact Int.cast_injective (α := ℚ) (congrFun h y)
  have li : LinearIndependent ℚ v := by
    apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    exact B.linearIndependent.map' ((embed Y).comp D.subtype)
      (LinearMap.ker_eq_bot.mpr (inj.comp Subtype.val_injective))
  have sz : r ≤ k := by
    let v' : Fin r → W := fun i => ⟨v i,vin i⟩
    have li' : LinearIndependent ℚ v' := LinearIndependent.of_comp W.subtype li
    have ub : finrank ℚ W ≤ Fintype.card (Fin k) := finrank_range_le_card g
    simpa using li'.fintype_card_le_finrank.trans ub
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (vin i)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℚ v)
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp li))
  refine ⟨r,sz,u,a,(fun i j => L (g j) i),fun i => (ha i).symm,?_⟩
  intro t c ht
  have mem : embed Y t ∈ W :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c,ht.symm⟩
  let T : D := ⟨t,mem⟩
  let d : Fin r → ℤ := B.repr T
  have eq : t = ∑ i, d i • u i := by
    have h := congrArg D.subtype (B.sum_repr T)
    rw [map_sum] at h
    simp_rw [map_smul] at h
    exact h.symm
  refine ⟨d,eq,fun i => ?_⟩
  have lc : Fintype.linearCombination ℚ v (fun i => (d i:ℚ)) = embed Y t := by
    rw [eq, map_sum,Fintype.linearCombination_apply]
    apply sum_congr rfl
    intro j _
    rw [map_smul,Int.cast_smul_eq_zsmul]
  have w := congrArg (fun M : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) =>
    M (fun i => (d i:ℚ)) i) hL
  simp only [LinearMap.comp_apply,LinearMap.id_apply,lc,ht,map_sum,map_smul,sum_apply,
    Pi.smul_apply,smul_eq_mul] at w
  exact w.symm


/-- Join the root of B to the root of A by one new edge. The root of
A remains the root of the new tree. -/
inductive Shape : Type → Type 1
  | leaf (X : Type) [Fintype X] : Shape X
  | join {X Y : Type} [Fintype X] [Fintype Y]
      (a : Shape X) (b : Shape Y) (cap : ℕ) : Shape (X × Y)

variable {X J K R : Type} [CommRing R]

/-- Using k ≤ cap labels is equivalent to padding unused labels by zero. -/
def Can {Z : Type} (t : Shape Z) (J : Type) (T : J → Z → R) : Prop :=
  match t with
  | @Shape.leaf _ _ => True
  | @Shape.join X Y _ _ a b d =>
    ∃ k ≤ d, ∃ (f : J × Fin k → X → R) (g : Fin k → Y → R),
      Can a _ f ∧ Can b _ g ∧
      ∀ j x y, T j (x,y) = ∑ i, f (j,i) x * g i y

theorem mix (t : Shape X) [Fintype J] (T : J → X → R) (h : Can t J T)
    (U : K → X → R) (W : K → J → R)
    (eq : ∀ u x, U u x = ∑ j, W u j * T j x) : Can t K U := by
  classical
  induction t generalizing J K with
  | leaf => trivial
  | @join X Y _ _ a b d ih _ =>
    obtain ⟨k,hk,f,g,hf,hg,ht⟩ := h
    let f' (u : K × Fin k) (x : X) := ∑ j, W u.1 j * f (j,u.2) x
    have can : Can a _ f' := by
      apply ih f hf f' (fun u j => if u.2 = j.2 then W u.1 j.1 else 0)
      intro u x
      simp [Fintype.sum_prod_type, ite_mul,f']
    refine ⟨k,hk,f',g,can,hg,?_⟩
    intro u x y
    simp only [eq,ht,f',Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [sum_comm]

/-- Integral descent, including the zero tensor and any finite family
of open root labels. Each join is allowed its own capacity. -/
theorem descent (t : Shape X) [Fintype J] (T : J → X → ℤ)
    (h : Can t J (fun j x => (T j x : ℚ))) : Can t J T := by
  classical
  induction t generalizing J with
  | leaf => trivial
  | @join X Y _ _ a b cap ihA ihB =>
    obtain ⟨k,hcap,f,g,hf,hg,ht⟩ := h
    obtain ⟨r,hr,u,A,B,hu,dec⟩ := lattice g
    have right : Can b _ u := by
      apply ihB
      apply mix b g hg _ A
      intro i y
      have e := congrFun (hu i) y
      simpa [embed,Finset.sum_apply] using e
    have step (j : J) (x : X) := dec (fun y => T j (x,y)) (fun i => f (j,i) x)
      (by funext y; simpa [embed,sum_apply] using ht j x y)
    choose coeff he hc using step
    let F (z : J × Fin r) (x : X) := coeff z.1 x z.2
    have left : Can a _ F := by
      apply ihA
      apply mix a f hf _ (fun z t => if z.1 = t.1 then B z.2 t.2 else 0)
      rintro ⟨j,i⟩ x
      simp [F,Fintype.sum_prod_type,ite_mul,hc,mul_comm]
    refine ⟨r,hr.trans hcap,F,u,left,right,?_⟩
    intro j x y
    simpa [sum_apply,F] using congrFun (he j x) y

theorem forest (t : Shape X) (T : X → ℤ) :
    Can t Unit (fun _ x => (T x : ℚ)) → Can t Unit (fun _ => T) :=
  descent t (fun _ => T)

end ATG.Tree
