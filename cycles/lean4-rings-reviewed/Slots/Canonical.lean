import Slots.Original

/-! 上同调比较的无标签表述。两个同构的源都是旧工程的实际商对象，
终点直接用第一卷在扭转 D 上按除子列所取的迭代锥。 -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge
variable {S G : Type} [AddCommGroup S] [Group G] {A : Seam S G} {n : ℕ}
    {M : ℝ} {c : S} {T : Atlas A c M}

theorem all_effective (Y : Family n T) (u : T.Place → ℝ) (b : Edge n → ℝ)
    (F : Functions A) (s : List (Tag n)) : Permitted A (s.map (board Y u b F).part) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rcases i with i|j|v
  · exact Y.ca i
  · unfold board
    simp only [Piece.named]
    exact Y.guards _ (by omega)
  · exact fun v => (T.pays Y.pay v).1

variable [Fintype G] {L : Level G} (B : Board n A (L.At M))
    (R : Complexes n A L) (F : Functions A) (s : List (Tag n))
    (ok : Permitted A (s.map B.part))

structure Canonical where
  iso : ∀ U, Disjoint U (Link.labels s) →
    (R.embed.obj ((B.small R).slot U (Link.labels s)) ≅
    (H R.Big 0).obj (((model R M).slot F (s.map B.part) ok).obj (B.corner U)))
  top : ∀ U t, R.embed.map ((B.small R).proj U (Link.labels s)) ≫ (iso U t).hom =
    (R.compare (B.atCorner U) 0).hom ≫
      (H R.Big 0).map ((model R M).enter F (B.corner U) (s.map B.part) ok)
  natural : ∀ {U V} (h : U ⊆ V) t v,
    R.embed.map (descend (B.small R) h (Link.labels s)) ≫ (iso U t).hom =
      (iso V v).hom ≫ (H R.Big 0).map
        (((model R M).slot F (s.map B.part) ok).up (B.anti h))

def canonical (nd : s.Nodup) (u : (B.chain R).Upper) : Canonical B R F s ok where
  iso := B.compareSlot R F s nd ok u
  top _ t := B.compareSlot_top R F s nd ok u t
  natural h t v := B.compareSlot_natural R F s nd ok u h t v

namespace Canonical
variable {B R F s ok}

theorem unique (e : Canonical B R F s ok) (U : Finset (Tag n)) (t : Disjoint U (Link.labels s))
    (g : R.embed.obj ((B.small R).slot U (Link.labels s)) ⟶
      (H R.Big 0).obj (((model R M).slot F (s.map B.part) ok).obj (B.corner U)))
    (h : R.embed.map ((B.small R).proj U (Link.labels s)) ≫ g =
      (R.compare (B.atCorner U) 0).hom ≫
        (H R.Big 0).map ((model R M).enter F (B.corner U) (s.map B.part) ok)) :
    g = (e.iso U t).hom := by
  apply (cancel_epi (R.embed.map ((B.small R).proj U (Link.labels s)))).mp
  exact h.trans (e.top U t).symm

instance : Subsingleton (Canonical B R F s ok) := by
  constructor
  intro e f
  have same : e.iso = f.iso := by
    funext U t
    exact Iso.ext (f.unique U t _ (e.top U t))
  cases e
  cases f
  congr

end Canonical
end SlotBridge
