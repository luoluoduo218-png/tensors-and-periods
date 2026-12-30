import Slots.Board
import Slots.Transfer
import ATG.Cohomology

/-!
Use a single diagram R in both categories. No input identifying
any cones or quotient objects is needed at this step.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset ATG.Cycle ATG.Cycle.Fine

namespace SlotBridge.Board
variable {S G : Type} [AddCommGroup S] [Group G] [Fintype G]
    {n : ℕ} {L : Level G} {A : Seam S G} {M : ℝ}
    (B : Board n A (L.At M)) (R : Complexes n A L)

abbrev atCorner (U : Finset (Tag n)) := L.atBand M (B.corner U)

def chain : Cube (Tag n) R.Big where
  obj U := R.R (B.atCorner U)
  up {U V} h := R.up (X:=B.atCorner V) (Y:=B.atCorner U) (L.expand_below (B.anti h))
  ident U := R.ident (B.atCorner U)
  comp {U V W} h k := R.comp (X:=B.atCorner W) (Y:=B.atCorner V) (Z:=B.atCorner U)
    (L.expand_below (B.anti k)) (L.expand_below (B.anti h))

def small : WideCube (Tag n) R.C := (R.sections M).cube B.corner (fun h => B.anti h)

def link : Link (B.small R) (B.chain R) R.embed where
  base U := R.compare (B.atCorner U) 0
  comm {U V} h := by
    change R.embed.map (R.transport (X:=B.atCorner V) (Y:=B.atCorner U)
      (L.expand_below (B.anti h))) ≫ (R.compare (B.atCorner U) 0).hom = _
    rw [R.mapped, assoc, assoc, Iso.inv_hom_id, comp_id]
    rfl

/-- Comparison at any background, for every finite list of labels. -/
def iso (u : (B.chain R).Upper) (s : List (Tag n)) (U : Finset (Tag n)) :
    R.embed.obj ((B.small R).slot U (Link.labels s)) ≅
      (H R.Big 0).obj ((B.chain R).K s U) :=
  ((B.link R).compare u s).iso U

theorem triangle (u : (B.chain R).Upper) (s : List (Tag n)) (U : Finset (Tag n)) :
    R.embed.map ((B.small R).proj U (Link.labels s)) ≫ (B.iso R u s U).hom =
      (R.compare (B.atCorner U) 0).hom ≫ (H R.Big 0).map ((B.chain R).entry U s) :=
  ((B.link R).compare u s).spec U

theorem natural (u : (B.chain R).Upper) (s : List (Tag n)) {U V : Finset (Tag n)}
    (h : U ⊆ V) :
    R.embed.map (descend (B.small R) h (Link.labels s)) ≫ (B.iso R u s U).hom =
      (B.iso R u s V).hom ≫ (H R.Big 0).map (((B.chain R).total s).up h) :=
  ((B.link R).compare u s).natural h

end SlotBridge.Board
