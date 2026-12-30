import Slots.Frame

/-!
The four actual maps of ATG.Cycle.Fine.Family.Rules. No Euler
calculation, no asymptotics and no cycle formula are used here.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Frame

variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {A : Seam S G} {n : ℕ} {L : Level G} {M : ℝ} {R : Complexes n A L}
    (fr : SlotBridge.Frame R)
include fr

theorem forest_mono (B : Board n A (L.At M)) (u : (B.chain R).Upper)
    (T : Finset (Tag n)) (s : List (Tag n)) (a : Tag n)
    (nd : (a::s).Nodup) (f : Piece.Forest A ((a::s).map B.part)) :
    Mono ((B.small R).rise T (Link.labels s) a) :=
  (B.link R).rise_mono_clean u s T a
    (fun clean => fr.forest B T _ nd clean f (-1) (by decide))

variable (F : Functions A) (c : S) (M : ℝ) (hc : A.cut c)
    (wc : window A c (-M) (-1))
    (Y : Family n ((L.places M).atlas A F c M hc wc)) (u : L.At M → ℝ) (b : Edge n → ℝ)
    (upper : ((board Y u b F).chain R).Upper)
include upper

theorem path (i : ℕ) (hi : i < n+2) (U : Finset (Tag n)) :
    Mono (((board Y u b F).small R).rise U (edges (edgeTag n) i) (edgeTag n i)) := by
  rw [← path_labels]
  exact fr.forest_mono _ upper U (pathList n i) (edgeTag n i)
    (path_nodup (i+1) hi) (path_forest Y u b F (i+1) hi)

theorem pin :
    Mono (((board Y u b F).small R).rise ∅ (edges (edgeTag n) (n+2)) (lastTag n true)) := by
  rw [← path_labels]
  exact fr.forest_mono _ upper ∅ _ _ (end_nodup n true) (pin_forest Y u b F)

theorem join (i : ℕ) (hi : i < n+1)
    (units : commonUnits A (Y.h i) (atEdge Y.d (i+1)) (Y.h (i+1))) :
    ((board Y u b F).small R).rise ∅ {guardTag n i,edgeTag n (i+1)} (guardTag n (i+1)) = 0 :=
  (((board Y u b F).link R).rise_zero_iff upper [guardTag n i,edgeTag n (i+1)]
    ∅ (guardTag n (i+1))).mpr
    (fr.rule4 _ _ _ _ (join_nodup i hi) (join_config Y u b F i hi units) 0)

theorem closePair
    (paid : ∀ v, 0 ≤ ((L.places M).atlas A F c M hc wc).duration (Y.h (n+1)) v ∧
      ∀ t ∈ ((L.places M).atlas A F c M hc wc).tests (Y.h (n+1)) v,
        t ≤ ((L.places M).atlas A F c M hc wc).duration (Y.h (n+1)) v) :
    ((board Y u b F).small R).rise ∅
      {guardTag n (n+1), lastTag n false} (lastTag n true) = 0 :=
  (((board Y u b F).link R).rise_zero_iff upper [guardTag n (n+1),lastTag n false]
    ∅ (lastTag n true)).mpr
    (fr.rule3 _ _ _ _ (close_nodup n) (close_config L F c M hc wc Y u b paid) 0)

end SlotBridge.Frame
