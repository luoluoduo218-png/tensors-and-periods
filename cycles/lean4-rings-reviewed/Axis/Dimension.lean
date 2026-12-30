import Axis.Vector

/-! Positive length on a genuine small abelian category. The kernel
and cokernel equation follows from ordinary rank-nullity. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Vector

def dim (V : Obj) := Module.finrank ℚ (inc.obj V)

theorem dim_zero {X : Obj} (a : IsZero X) : dim X = 0 := by
  have h := (IsZero.iff_id_eq_zero X).mp a
  have e : 𝟙 (inc.obj X) = 0 := by rw [← inc.map_id,h,Functor.map_zero]
  haveI : Subsingleton (inc.obj X) := by
    refine ⟨fun v w => ?_⟩
    have s (v : inc.obj X) : v = 0 := by
      have z := congrArg (fun f : inc.obj X ⟶ inc.obj X => f.hom v) e
      exact z
    exact (s v).trans (s w).symm
  exact Module.finrank_zero_of_subsingleton

theorem balance {X Y : Obj} (f : X ⟶ Y) :
    dim Y + dim (kernel f) = dim X + dim (cokernel f) := by
  have k := PreservesKernel.iso inc f ≪≫ ModuleCat.kernelIsoKer (inc.map f)
  have c := PreservesCokernel.iso inc f ≪≫ ModuleCat.cokernelIsoRangeQuotient (inc.map f)
  have a : dim (kernel f) = Module.finrank ℚ (LinearMap.ker (inc.map f).hom) :=
    k.toLinearEquiv.finrank_eq
  have z : dim (cokernel f) =
      Module.finrank ℚ ((inc.obj Y) ⧸ LinearMap.range (inc.map f).hom) :=
    c.toLinearEquiv.finrank_eq
  rw [a,z]
  unfold dim
  have t := (inc.map f).hom.finrank_range_add_finrank_ker
  have q := Submodule.finrank_quotient_add_finrank (LinearMap.range (inc.map f).hom)
  omega

def length : Length Obj where
  val V := dim V
  nn _ := Nat.cast_nonneg _
  zero _ z := by rw [dim_zero z,Nat.cast_zero]
  iso e := congrArg Nat.cast (inc.mapIso e).toLinearEquiv.finrank_eq
  exact f := by exact_mod_cast balance f

def line : Obj := (1 : ℕ)

theorem one : length.val line = 1 := by
  change (Module.finrank ℚ (Fin 1 → ℚ) : ℝ) = _
  simp

end RimEuler.Vector
