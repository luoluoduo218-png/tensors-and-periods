import Axis.Offset

/-! A single change of the indexing divisor across all bands.
The complexes, length functor and maps remain those of R. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Rebase
variable (b : Fin n → Signed G) (r : Edge n → ℝ)

def world (L : Level G) (X : Twist n (Signed G) L.All) :
    Twist n (Signed G) L.All where
  unary i v := X.unary i v - Sum.elim (fun _ => r i) (fun _ => 0) v
  rim := X.rim
  chord := X.chord + b

theorem expand (X : Div n L M) :
    L.expand M (put b r X) = world b r L (L.expand M X) := by
  refine twist_ext (fun i v => ?_) (fun _ => rfl) (fun _ => rfl)
  by_cases hv : ∃ u, L.place M u = v
  · obtain ⟨u,rfl⟩ := hv
    simp only [Level.expand,world,put,(L.distinct M).extend_apply]
    cases u <;> simp [Level.unit,Level.place]
  rcases v with a|a
  · exact (hv ⟨.inl a,rfl⟩).elim
  · simp [Level.expand,world,Function.extend,hv]

def send (X : L.Divisor n (Signed G)) : L.Divisor n (Signed G) := by
  refine ⟨world b r L X.val,?_⟩
  obtain ⟨m,Y,h⟩ := X.property
  exact ⟨m,put b r Y,(expand b r Y).trans (congrArg (world b r L) h)⟩

theorem at_band (X : Div n L M) : send b r (L.atBand M X) = L.atBand M (put b r X) :=
  Subtype.ext (expand b r X).symm

theorem send_order {X Y : L.Divisor n (Signed G)} (u : Below (seam G) X.val Y.val) :
    Below (seam G) (send b r X).val (send b r Y).val :=
  ⟨fun i v => sub_le_sub_right (u.1 i v) _,u.2.1,
    fun j t g => add_le_add_right (u.2.2 j t g) ((b j g).val t)⟩

theorem send_one {X Y : L.Divisor n (Signed G)} (u : Mix.Single X Y) :
    Mix.Single (send b r X) (send b r Y) := by
  obtain ⟨a,h⟩ := u
  refine ⟨a,fun q hq => ?_⟩
  have e := h q hq
  rcases q with i|e'|j
  · have d := Sum.inl.inj e
    simp only [Mix.item,send,world,d]
  · exact e
  · have d := Sum.inr.inj e
    simp only [Mix.item,send,world,Pi.add_apply,d]

/-- Even the single-cut condition is inherited, without assuming
monicity on any new diagram. -/
def pull (Q : Raw n (seam G) L) : Raw n (seam G) L where
  C := Q.C
  len := Q.len
  Big := Q.Big
  embed := Q.embed
  R X := Q.R (send b r X)
  finite X := Q.finite (send b r X)
  up {X Y} h := Q.up (X:=send b r X) (Y:=send b r Y) (send_order b r (X:=X) (Y:=Y) h)
  ident X := Q.ident (send b r X)
  comp {X Y Z} h k := Q.comp (X:=send b r X) (Y:=send b r Y) (Z:=send b r Z)
    (send_order b r (X:=X) (Y:=Y) h) (send_order b r (X:=Y) (Y:=Z) k)
  amplitude X := Q.amplitude (send b r X)
  single {X Y} h s := Q.single (X:=send b r X) (Y:=send b r Y)
    (send_order b r (X:=X) (Y:=Y) h) (send_one b r s)

variable (Q : Raw n (seam G) L)

theorem at_pull (X : Div n L M) :
    atDiv (pull b r Q).diagram X = atDiv Q.diagram (put b r X) := by
  change Q.diagram.euler (send b r (L.atBand M X)) = _
  rw [at_band]
  rfl


end Rebase
namespace Background
variable (b : Fin n → Signed G) {D : Spectrum G Ω} (Q : Raw n (seam G) L)

abbrev pull := Rebase.pull b (chordCharge b) Q

theorem at_pull (X : Div n L M) :
    atDiv (pull b Q).diagram X = atDiv Q.diagram (put b X) :=
  Rebase.at_pull b (chordCharge b) Q X

theorem inertia (hb : Null D b) (h : ∑ v, L.archWeight v = 1)
    (w : Inertia Q.diagram D) : Inertia (pull b Q).diagram D := by
  intro m X c j hj
  change IsZero ((H Q.Big j).obj (Q.R (Rebase.send b (chordCharge b) (L.atBand m X))))
  rw [Rebase.at_band]
  exact w m _ (transport_wide b hb h c) j hj


end Background
end RimEuler
