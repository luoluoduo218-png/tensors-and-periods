import ATG.Quotient
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The exact sequence for a pair of nested cuts. No length function
is needed to construct it. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle.Fine
namespace SlotBridge.Nested
variable {C : Type} [Category.{0} C] [Abelian C] {W : C} {A B : Subobject W} (le : A ≤ B)

def onto : cokernel A.arrow ⟶ cokernel B.arrow :=
  cokernel.desc _ (cokernel.π _) (killed le _ (cokernel.condition _))

@[reassoc]
theorem projects : cokernel.π A.arrow ≫ onto le = cokernel.π B.arrow :=
  cokernel.π_desc _ _ _

instance : Epi (onto le) := epi_of_epi_fac (projects le)

theorem unique (f : cokernel A.arrow ⟶ cokernel B.arrow)
    (h : cokernel.π A.arrow ≫ f = cokernel.π B.arrow) : f = onto le :=
  (cancel_epi (cokernel.π A.arrow)).mp (h.trans (projects le).symm)

def into : cokernel (Subobject.ofLE _ _ le) ⟶ cokernel A.arrow :=
  cokernel.desc _ (B.arrow ≫ cokernel.π A.arrow) (by
    rw [← assoc,Subobject.ofLE_arrow,cokernel.condition])

@[reassoc]
theorem factors : cokernel.π (Subobject.ofLE _ _ le) ≫ into le =
    B.arrow ≫ cokernel.π A.arrow := cokernel.π_desc _ _ _

instance : Mono (into le) := by
  let S := ShortComplex.mk (Subobject.ofLE _ _ le) (B.arrow ≫ cokernel.π A.arrow)
    (by rw [← assoc,Subobject.ofLE_arrow,cokernel.condition])
  apply S.exact_iff_mono_cokernel_desc.mp
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' (Subobject.ofLE _ _ le) S.zero ?_
  intro Z k h
  have z : (k ≫ B.arrow) ≫ cokernel.π A.arrow = 0 := (assoc ..).trans h
  refine ⟨Abelian.monoLift _ _ z,?_⟩
  apply (cancel_mono B.arrow).mp
  rw [assoc,Subobject.ofLE_arrow,Abelian.monoLift_comp]

theorem composite : into le ≫ onto le = 0 := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _ le))).mp
  rw [factors_assoc,projects,cokernel.condition,comp_zero]

def sequence := ShortComplex.mk (into le) (onto le) (composite le)

theorem short_exact : (sequence le).ShortExact := by
  refine {
    exact := ?_
    mono_f := inferInstanceAs (Mono (into le))
    epi_g := inferInstanceAs (Epi (onto le)) }
  apply ShortComplex.exact_of_g_is_cokernel
  refine CokernelCofork.IsColimit.ofπ' (onto le) (composite le) ?_
  intro Z k h
  have z : B.arrow ≫ cokernel.π A.arrow ≫ k = 0 := by
    rw [← assoc,← factors,assoc,h,comp_zero]
  refine ⟨cokernel.desc _ _ z,?_⟩
  apply (cancel_epi (cokernel.π A.arrow)).mp
  rw [projects_assoc,cokernel.π_desc]

def kernel_iso : kernel (onto le) ≅ cokernel (Subobject.ofLE _ _ le) :=
  (kernelIsKernel (onto le)).conePointUniqueUpToIso (short_exact le).fIsKernel

end SlotBridge.Nested
