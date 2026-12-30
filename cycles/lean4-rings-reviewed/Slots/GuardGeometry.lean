import Slots.Paths

/-! The two guard configurations, before taking any cohomology.
Coordinates are absolute-label coordinates on axes numbered from zero. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {n : ℕ} {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G}

def ThreeAxes (A : Seam S G) (a b g : Piece n S I) : Prop :=
  ∃ (i j k : ℕ) (p q r : Side n) (x y z : S),
    i < j ∧ j < k ∧ k < n+3 ∧
    p.ends = (i,j) ∧ q.ends = (j,k) ∧ r.ends = (i,k) ∧
    a = .edge p x ∧ b = .edge q y ∧ g = .edge r z ∧
    A.cut x ∧ A.cut y ∧ A.cut z ∧ commonUnits A x y z

/-- The cut H₀ is the actual first path label, not a second copy. -/
theorem guard_piece (P : I → ℝ) (d : Edge n → S) (h : ℕ → S) (first : h 0 = atEdge d 0)
    (i : ℕ) (hi : i ≤ n+1) :
    ∃ p : Side n, p.ends = (0,i+1) ∧
      Piece.named P d h (guardTag n i) = .edge p (h i) := by
  cases i with
  | zero =>
    exact ⟨.inl ⟨0,by omega⟩,edge_ends 0 (by omega),
      by rw [guardTag,edge_position _ _ _ _ (by omega),first]⟩
  | succ i =>
    let j : Fin (n+1) := ⟨i,by omega⟩
    rw [show guardTag n (i+1) = Sum.inr (.inl j) from aux_tag j, Piece.named]
    by_cases e : j.val < n
    · rw [dif_pos e]
      exact ⟨_,rfl,rfl⟩
    rw [dif_neg e]
    refine ⟨.inl (close n),?_,rfl⟩
    have z : i = n := by change ¬ i < n at e; omega
    rw [Side.ends,if_pos rfl,z]

theorem join_nodup (i : ℕ) (hi : i < n+1) :
    [guardTag n i, edgeTag n (i+1), guardTag n (i+1)].Nodup := by
  rw [show guardTag n (i+1) = Sum.inr (.inl (⟨i,hi⟩ : Fin (n+1))) from aux_tag ⟨i,hi⟩,
    path_val _ (by omega)]
  cases i with
  | zero => rw [guardTag,path_val 0 (by omega)]; simp [Fin.ext_iff]
  | succ i =>
    rw [show guardTag n (i+1) = Sum.inr (.inl (⟨i,by omega⟩ : Fin (n+1))) from
      aux_tag ⟨i,by omega⟩]
    simp [Fin.ext_iff]

theorem close_nodup (n : ℕ) :
    [guardTag n (n+1),lastTag n false,lastTag n true].Nodup := by
  simp [guardTag,lastTag]

variable {c : S} {M : ℝ} {T : Atlas A c M}
    (Y : Family n T) (u : T.Place → ℝ) (b : Edge n → ℝ) (F : Functions A)

theorem join_config (i : ℕ) (hi : i < n+1)
    (units : commonUnits A (Y.h i) (atEdge Y.d (i+1)) (Y.h (i+1))) :
    ThreeAxes A ((board Y u b F).part (guardTag n i))
      ((board Y u b F).part (edgeTag n (i+1)))
      ((board Y u b F).part (guardTag n (i+1))) := by
  let P := T.duration (Y.h (n+1))
  obtain ⟨p,hp,ha⟩ := guard_piece P Y.d Y.h Y.first i hi.le
  obtain ⟨r,hr,hg⟩ := guard_piece P Y.d Y.h Y.first (i+1) hi
  refine ⟨0,i+1,i+2,p,.inl ⟨i+1,by omega⟩,r,Y.h i,atEdge Y.d (i+1),Y.h (i+1),
    by omega,by omega,by omega,hp,edge_ends _ (by omega),hr,ha,
    edge_position P Y.d Y.h _ (by omega),hg,Y.guards i hi.le,?_,Y.guards (i+1) hi,units⟩
  rw [atEdge,dif_pos (by omega)]
  exact Y.ca _

theorem end_pair :
    (board Y u b F).part (guardTag n (n+1)) =
      .edge (.inl (close n)) (Y.h (n+1)) ∧
    (board Y u b F).part (lastTag n false) = .edge (.inl (close n)) c ∧
    (board Y u b F).part (lastTag n true) = .pin (close n) (T.duration (Y.h (n+1))) ∧
    Side.ends (.inl (close n)) = (0,(close n).val) := by
  rw [show guardTag n (n+1) = Sum.inr (.inl (Fin.last n)) from aux_tag (Fin.last n)]
  simp [board,Piece.named,lastTag,Y.close_eq,Side.ends]

theorem thin_window {ρ : ℝ} {a : S} (ha : thin A M ρ a) : window A a 1 M := by
  obtain ⟨_,_,_,lo,up,_,_,_,band⟩ := ha
  exact fun x g hx => ⟨lo.trans (band x g hx).1,(band x g hx).2.1.trans up⟩

theorem separated (a c : S) (ha : window A a 1 M) (hc : window A c (-M) (-1)) :
    ∀ x g, ¬ (0 < A.val a x g ∧ 0 < A.val c x g) := by
  rintro x g ⟨hx,hy⟩
  linarith only [(ha x g hx).1,(hc x g hy).2]

end SlotBridge
