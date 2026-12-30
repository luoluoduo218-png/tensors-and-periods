import Slots.FourMaps
import Slots.Obstruction

/-! The path may be closed either by one pin or by the closing seam.
The two operations have different amplitude bounds. The exact kernel
below is the one used by the legacy Diagram.loss. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {n : ℕ} {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {A : Seam S G} {L : Level G} {M : ℝ} {R : Complexes n A L}
    {c : S} {T : Atlas A c M}

def finishing (n : ℕ) (z : Bool) := lastTag n z :: pathList n (n+2)

section
variable {C : Type} [Category.{0} C] [Abelian C]
    (W : WideCube (Tag n) C) (z : Bool)

abbrev branch := W.along ∅ (edgeTag n) (n+1) (lastTag n z)

def branchKernel : kernel (branch W z).f ≅
    kernel (W.rise ∅ (Link.labels (pathList n (n+2))) (lastTag n z)) := by
  rw [path_labels]
  let eq := congrArg (fun t : Subobject (W.W ∅) => cokernel t.arrow)
    (W.path_span ∅ (edgeTag n) (n+1))
  exact kernel.mapIso _ _ (Iso.refl _) (eqToIso eq).symm (by
    change (W.rise ∅ (edges (edgeTag n) (n+2)) (lastTag n z) ≫ eqToHom eq) ≫
      eqToHom eq.symm = 𝟙 _ ≫ _
    rw [assoc,eqToHom_trans]
    simp)

end

/- A board whose path labels give a certified forest. -/
namespace Frame

variable (fr : SlotBridge.Frame R) (Q : Board n A (L.At M))
    (bare : Piece.Forest A ((pathList n (n+2)).map Q.part))
    (upper : (Q.chain R).Upper)

include fr upper in
theorem marked_range (mark : Piece.Forest A ((finishing n true).map Q.part))
    (j : ℤ) (hj : j ≠ 0) :
    IsZero ((H R.Big j).obj ((Q.chain R).K (finishing n true) ∅)) := by
  rcases lt_or_gt_of_ne hj with h|h
  · exact fr.forest Q ∅ _ (end_nodup n true) (by simp) mark j h
  exact (Q.chain R).upper_total upper _ _ j h

include fr bare upper in
theorem closed_range (j : ℤ) (hj : j < -1 ∨ 0 < j) :
    IsZero ((H R.Big j).obj ((Q.chain R).K (finishing n false) ∅)) := by
  rcases hj with h|h
  · have dis : Disjoint (insert (lastTag n false) ∅)
        (Link.labels (pathList n (n+2))) := by
      rw [Link.labels_eq,disjoint_insert_left]
      exact ⟨fun m => end_new _ _ le_rfl (List.mem_toFinset.mp m),by simp⟩
    exact cone_below (((Q.chain R).total (pathList n (n+2))).inc ∅ (lastTag n false)) j
      (fr.forest Q ∅ _ (path_nodup _ le_rfl) (by simp) bare j (by omega))
      (fr.forest Q _ _ (path_nodup _ le_rfl) dis bare (j+1) (by omega))
  exact (Q.chain R).upper_total upper _ _ j h

def branch_negative (fr : SlotBridge.Frame R) (Q : Board n A (L.At M))
    (bare : Piece.Forest A ((pathList n (n+2)).map Q.part)) (upper : (Q.chain R).Upper)
    (z : Bool) :
    R.embed.obj (kernel (branch (Q.small R) z).f) ≅
      (H R.Big (-1)).obj ((Q.chain R).K (finishing n z) ∅) :=
  R.embed.mapIso (branchKernel (Q.small R) z) ≪≫
    (Q.link R).kernelIso upper (pathList n (n+2)) ∅ (lastTag n z)
      (fr.forest Q ∅ _ (path_nodup _ le_rfl) (by simp) bare (-1) (by decide))

include fr bare upper in
theorem closure_criterion :
    Mono ((Q.small R).rise ∅ (edges (edgeTag n) (n+2)) (lastTag n false)) ↔
      IsZero ((H R.Big (-1)).obj ((Q.chain R).K (finishing n false) ∅)) := by
  rw [← path_labels]
  exact (Q.link R).obstruction_iff upper _ _ _
    (fr.forest Q ∅ _ (path_nodup _ le_rfl) (by simp) bare (-1) (by decide))

end Frame
end SlotBridge
