import Slots.Transport

/-! The original divisor slot and the labelled cube are canonically
isomorphic on every clean corner. The isomorphisms intertwine all
increases and the top summand. No vanishing is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge.Board
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G] {A : Seam S G}
    {n : ℕ} {L : Level G} {M : ℝ} (B : Board n A (L.At M))
    (R : Complexes n A L) (F : Functions A)

theorem absent {a : Tag n} {s : List (Tag n)} (nd : (a::s).Nodup) :
    a ∉ Link.labels s := by
  rw [Link.labels_eq,List.mem_toFinset]
  exact (List.nodup_cons.mp nd).1

def reindex : (s : List (Tag n)) → s.Nodup →
    (ok : Permitted A (s.map B.part)) →
    Match B ((B.chain R).total s) ((model R M).slot F (s.map B.part) ok) (Link.labels s)
  | [], _, _ =>
    { iso := fun _ _ => Iso.refl _
      comm := fun h _ _ => by rw [Iso.refl_hom,Iso.refl_hom,comp_id,id_comp]; rfl }
  | _::s, nd, ok => (reindex s nd.of_cons ok.tail).cut F (absent nd) ok.head

variable (s : List (Tag n)) (nd : s.Nodup) (ok : Permitted A (s.map B.part))
    {T U : Finset (Tag n)}

theorem reindex_top (t : Disjoint T (Link.labels s)) :
    (B.chain R).entry T s ≫ ((B.reindex R F s nd ok).iso T t).hom =
      (model R M).enter F (B.corner T) (s.map B.part) ok := by
  induction s with
  | nil => simp [Cube.entry,reindex,Twists.enter]; rfl
  | cons a s ih =>
    let v := B.reindex R F s nd.of_cons ok.tail
    have e := (mappingCone.triangleMap _ _ _ _
      (v.align F (absent nd) ok.head t)).comm₂
    rw [Cube.entry,assoc]
    erw [e,← assoc,ih nd.of_cons ok.tail (Match.lower t)]
    rfl

theorem reindex_up (h : T ⊆ U) (t : Disjoint T (Link.labels s))
    (u : Disjoint U (Link.labels s)) :
    ((B.chain R).total s).up h ≫ ((B.reindex R F s nd ok).iso T t).hom =
      ((B.reindex R F s nd ok).iso U u).hom ≫
      ((model R M).slot F (s.map B.part) ok).up (B.anti h) :=
  (B.reindex R F s nd ok).comm h t u

/-- The original unlabelled slot is used on the right. -/
def compareSlot (upper : (B.chain R).Upper) (T : Finset (Tag n))
    (t : Disjoint T (Link.labels s)) :
    R.embed.obj ((B.small R).slot T (Link.labels s)) ≅
      (H R.Big 0).obj (((model R M).slot F (s.map B.part) ok).obj (B.corner T)) :=
  B.iso R upper s T ≪≫ (H R.Big 0).mapIso ((B.reindex R F s nd ok).iso T t)

theorem compareSlot_top (upper : (B.chain R).Upper) (t : Disjoint T (Link.labels s)) :
    R.embed.map ((B.small R).proj T (Link.labels s)) ≫ (B.compareSlot R F s nd ok upper T t).hom =
      (R.compare (B.atCorner T) 0).hom ≫ (H R.Big 0).map
        ((model R M).enter F (B.corner T) (s.map B.part) ok) := by
  rw [compareSlot,Iso.trans_hom,Functor.mapIso_hom,← assoc,B.triangle,assoc,
    ← Functor.map_comp,B.reindex_top]

theorem compareSlot_natural (upper : (B.chain R).Upper)
    (h : T ⊆ U) (t : Disjoint T (Link.labels s)) (u : Disjoint U (Link.labels s)) :
    R.embed.map (descend (B.small R) h (Link.labels s)) ≫
        (B.compareSlot R F s nd ok upper T t).hom =
      (B.compareSlot R F s nd ok upper U u).hom ≫
        (H R.Big 0).map (((model R M).slot F (s.map B.part) ok).up (B.anti h)) := by
  rw [compareSlot,compareSlot,Iso.trans_hom,Iso.trans_hom,
    Functor.mapIso_hom,Functor.mapIso_hom,← assoc,B.natural,assoc,assoc,
    ← Functor.map_comp,← Functor.map_comp,B.reindex_up]

end SlotBridge.Board
