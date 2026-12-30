import Slots.Board
import Slots.Transfer

/-! Forest certificates for the two monicity uses in the manuscript. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {n : ℕ}

def pathList (n : ℕ) : ℕ → List (Tag n)
  | 0 => []
  | k+1 => edgeTag n k :: pathList n k

theorem path_labels (n k : ℕ) :
    Link.labels (pathList n k) = edges (edgeTag n) k := by
  induction k with
  | zero => simp [pathList,Link.labels,edges]
  | succ k ih => rw [pathList,Link.labels,ih,edges,edges,range_add_one,image_insert]

theorem mem_path {k : ℕ} {a : Tag n} :
    a ∈ pathList n k ↔ ∃ i < k, edgeTag n i = a := by
  rw [← List.mem_toFinset,← Link.labels_eq,path_labels,edges,Finset.mem_image]
  simp only [mem_range]

theorem path_val (i : ℕ) (hi : i < n+2) :
    edgeTag n i = Sum.inl (⟨i,by omega⟩ : Edge n) :=
  path_tag (⟨i,hi⟩ : Fin (n+2))

theorem path_nodup (k : ℕ) (hk : k ≤ n+2) : (pathList n k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [pathList,List.nodup_cons]
    refine ⟨?_,ih (by omega)⟩
    intro h
    obtain ⟨i,hi,e⟩ := mem_path.mp h
    rw [path_val i (by omega),path_val k (by omega)] at e
    exact (ne_of_lt hi) (congrArg Fin.val (Sum.inl.inj e))

theorem end_new (k : ℕ) (z : Bool) (hk : k ≤ n+2) :
    lastTag n z ∉ pathList n k := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_path.mp h
  rw [path_val i (by omega)] at e
  cases z
  · have eq : i = n+2 := congrArg Fin.val (Sum.inl.inj e)
    omega
  · cases e

theorem end_nodup (n : ℕ) (z : Bool) :
    (lastTag n z :: pathList n (n+2)).Nodup :=
  List.nodup_cons.mpr ⟨end_new _ _ le_rfl,path_nodup _ le_rfl⟩

variable {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G}

theorem edge_position (P : I → ℝ) (d : Edge n → S) (h : ℕ → S) (i : ℕ) (hi : i < n+2) :
    Piece.named P d h (edgeTag n i) =
      .edge (.inl ⟨i,by omega⟩) (atEdge d i) := by
  rw [path_val i hi,Piece.named, atEdge,dif_pos (by omega)]

theorem edge_ends (i : ℕ) (hi : i < n+2) :
    Side.ends (n:=n) (.inl ⟨i,by omega⟩) = (i,i+1) := by
  rw [Side.ends,if_neg]
  intro e
  exact (ne_of_lt hi) (congrArg Fin.val e)

theorem leaf_certificate (P : I → ℝ) (d : Edge n → S) (h : ℕ → S)
    (ca : ∀ j, A.cut (d j)) (k : ℕ) (hk : k ≤ n+2) :
    Piece.Leaves A ((pathList n k).map (Piece.named P d h)) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [pathList,List.map_cons,edge_position P d h k (by omega)]
    refine .node (ih (by omega)) ?_ ?_
    · rw [atEdge,dif_pos (by omega)]
      exact ca _
    · intro q y hq
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hq
      obtain ⟨i,hi,rfl⟩ := mem_path.mp ha
      rw [edge_position _ _ _ _ (by omega)] at he
      cases he
      rw [edge_ends k (by omega),edge_ends i (by omega)]
      simp only
      omega

variable {c : S} {M : ℝ} {T : Atlas A c M}
    (Y : Family n T) (u : T.Place → ℝ) (b : Edge n → ℝ) (F : Functions A)

theorem path_forest (k : ℕ) (hk : k ≤ n+2) :
    Piece.Forest A ((pathList n k).map (board Y u b F).part) :=
  .bare (leaf_certificate _ _ _ Y.ca k hk)

theorem pin_forest :
    Piece.Forest A ((lastTag n true :: pathList n (n+2)).map (board Y u b F).part) :=
  .one (close n) (T.duration (Y.h (n+1)))
    (leaf_certificate _ _ _ Y.ca _ le_rfl) (fun v => (T.pays Y.pay v).1)

end SlotBridge
