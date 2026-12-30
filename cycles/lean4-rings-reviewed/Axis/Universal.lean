import Axis.Transitions
import Axis.Three

/-! Realization test. The raw cochain diagram alone can carry
arbitrary real Euler values. Further structural rules are essential. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Graded

open scoped ZeroObject

open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

theorem antisymm {X Y : L.Divisor n (Signed G)}
    (a : Below (seam G) X.val Y.val) (b : Below (seam G) Y.val X.val) : X = Y := by
  apply Subtype.ext
  refine twist_ext (fun i v => le_antisymm (a.1 i v) (b.1 i v)) (fun i => ?_) (fun j => ?_)
  · funext g
    exact Subtype.ext (funext fun t => le_antisymm (a.2.1 i t g) (b.2.1 i t g))
  · funext g
    exact Subtype.ext (funext fun t => le_antisymm (a.2.2 j t g) (b.2.2 j t g))

abbrev Domain (n : ℕ) (L : Level G) := Outside n G × L.Divisor n (Signed G)
variable (t : Domain n L → ℝ)

def realize : System n L where
  C := Gr
  len := size
  Big := Gr
  embed := 𝟭 Gr
  R b X := model (t (b,X))
  finite b X j := ⟨term (t (b,X)) j,⟨(read _ _).symm⟩⟩
  up {b c X Y} _ _ := move t (b,X) (c,Y)
  ident b X := same t (b,X)
  comp {b c d X Y Z} l r a e := by
    apply transit
    rintro u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    have h : b = c := by
      funext i g
      exact Subtype.ext (funext fun s => le_antisymm (l i s g) (r i s g))
    exact Prod.ext h (antisymm a e)
  amplitude _ _ j hj := outside _ j (by omega)
  single b {X Y} _ _ := Lines.neg_zero _ (outside _ _ (by decide)) (inj t (b,X) (b,Y))

theorem actual (X : Div n L M) (b : Outside n G) :
    atAll (realize t) X b = t (b,L.atBand M X) := by
  let Q := restrict (realize t) b
  exact (unique (F:=𝟭 Gr) size (n+4) (reps Q.diagram (L.atBand M X)) (values _)).trans
    (total _ (n+1))

theorem slots (b : Outside n G) : SlotFinite (restrict (realize t) b).diagram :=
  fun _ _ => ⟨fun _ => ⟨_,Iso.refl _⟩⟩

theorem calibrated (z : t (0,L.atBand 0 (rectangle n L 0)) = 1) :
    UnitSections (realize t) ∧ normalization (realize t) = 1 := by
  have u : UnitSections (realize t) := by
    intro j hj
    change IsZero ((H Gr j).obj (model (t (0,L.atBand 0 (rectangle n L 0)))))
    rw [z]
    exact unit j hj
  refine ⟨u,?_⟩
  rw [← unit_value u 0,actual,z]

end RimEuler.Graded
