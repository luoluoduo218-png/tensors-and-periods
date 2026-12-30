import Slots.Propagation
import Slots.Canonical

/-! The surjection of §4.2 on the actual H⁰ objects of the two
divisor slots. The input consists only of the two zero maps. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Propagation

variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G] {A : Seam S G} {n : ℕ}
    {L : Level G} {M : ℝ} (B : Board n A (L.At M)) (R : Complexes n A L) (F : Functions A)
    (ok : ∀ s : List (Tag n), Permitted A (s.map B.part))

abbrev finalH (b : Bool) := (H R.Big 0).obj
  (((model R M).slot F ((finishing n b).map B.part) (ok _)).obj (B.corner ∅))

abbrev enter (b : Bool) := (H R.Big 0).map
  ((model R M).enter F (B.corner ∅) ((finishing n b).map B.part) (ok _))

variable (w : (B.chain R).Upper) (h : Step (B.small R)) (z : Stop (B.small R))

def compareEnd (b : Bool) :
    R.embed.obj ((B.small R).slot ∅ (Link.labels (finishing n b))) ≅ finalH B R F ok b :=
  B.compareSlot R F (finishing n b) (end_nodup n b) (ok _) w ∅ (by simp)

theorem end_top (b : Bool) :
    R.embed.map ((B.small R).proj ∅ (Link.labels (finishing n b))) ≫ (compareEnd B R F ok w b).hom =
      (R.compare (B.atCorner ∅) 0).hom ≫ enter B R F ok b :=
  B.compareSlot_top R F (finishing n b) (end_nodup n b) (ok _) w (by simp)

include w in
theorem enters_epi (b : Bool) : Epi (enter B R F ok b) :=
  epi_of_epi_fac (end_top B R F ok w b).symm

def push : finalH B R F ok true ⟶ finalH B R F ok false :=
  (compareEnd B R F ok w true).inv ≫ R.embed.map (surjection (B.small R) h z) ≫
    (compareEnd B R F ok w false).hom

theorem push_square :
    R.embed.map (surjection (B.small R) h z) ≫ (compareEnd B R F ok w false).hom =
      (compareEnd B R F ok w true).hom ≫ push B R F ok w h z := by
  rw [push,Iso.hom_inv_id_assoc]

theorem push_top : enter B R F ok true ≫ push B R F ok w h z = enter B R F ok false := by
  apply (cancel_epi (R.compare (B.atCorner ∅) 0).hom).mp
  rw [← assoc,← end_top B R F ok w,assoc,← push_square,← assoc,
    ← Functor.map_comp,top,end_top]

def push_kernel :
    kernel (push B R F ok w h z) ≅
      R.embed.obj (cokernel (Subobject.ofLE _ _ (inclusion (B.small R) h z))) :=
  (kernel.mapIso _ _ _ _ (push_square B R F ok w h z)).symm ≪≫
    (PreservesKernel.iso R.embed (surjection _ h z)).symm ≪≫
    R.embed.mapIso (kernel_iso _ h z)

def Result : Prop :=
  ∃ le : side (B.small R) true ≤ side (B.small R) false,
  ∃! f : finalH B R F ok true ⟶ finalH B R F ok false,
    enter B R F ok true ≫ f = enter B R F ok false ∧ Epi f ∧
    Nonempty (kernel f ≅ R.embed.obj (cokernel (Subobject.ofLE _ _ le)))

include w h z in
theorem result : Result B R F ok := by
  haveI := enters_epi B R F ok w true
  haveI := enters_epi B R F ok w false
  have p := push_top B R F ok w h z
  refine ⟨inclusion _ h z,push B R F ok w h z,
    ⟨p,epi_of_epi_fac p,⟨push_kernel B R F ok w h z⟩⟩,?_⟩
  exact fun _ e => (cancel_epi (enter B R F ok true)).mp (e.1.trans p.symm)

end SlotBridge.Propagation
