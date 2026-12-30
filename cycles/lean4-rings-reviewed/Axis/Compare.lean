import Axis.Public

/-! Independent agreement on the actual one-slot object and the
signed difference in the local manuscript §3, equation (4). -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Paper
variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {R : Complexes n (seam G) L} {D : Spectrum G Ω}

theorem formula_four (H : ActiveForests R D) (h : ∑ v, L.archWeight v = 1)
    (inert : Inertia R D) (X : Div n L M) (c : Clean D X) (i : Edge n) (P : L.At M → ℝ) :
    atDiv R (plus X i P) - atDiv R X =
      unitLength R * mass L M P * matching D X (univ.erase i) := by
  have q := signed_difference (active_source H) h inert (X:=plus X i P) (Y:=X)
    i c rfl rfl (fun j hj => by funext v; simp [plus,hj])
  rw [width_plus,if_pos rfl,add_sub_cancel_left] at q
  rw [match_eq D X c]
  exact q

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem restore (P : Pin n L M) (X : Div n L M) : plus (P.lower X) P.axis P.pole = X := by
  refine twist_ext (fun j v => ?_) (fun i => congrFun (P.same_rim X) i)
    (fun j => congrFun (P.same_chord X) j)
  simp only [plus,Pin.lower,Pin.piece,Piece.lower,Piece.pole,sub_add_cancel]

/-- The printed effective deletion rule also prices every actual
finite representative of the one-slot complex. -/
theorem price_from_print (H : DeletionRR R D) (P : Pin n L M) (X : Div n L M)
    (g : Graph.forest (Graph.subgraph (gamma D X) (univ.erase P.axis)))
    (a : FiniteH R.embed (P.slot X R)) :
    euler R.len (n+4) a = unitLength R * P.mass * matching D X (univ.erase P.axis) := by
  have e := restore P X
  have u : gamma D (P.lower X) = gamma D X :=
    by change gamma D (plus (P.lower X) P.axis P.pole) = gamma D X; rw [e]
  have d := H (P.lower X) P.axis P.pole P.effective (by rw [u]; exact g)
  have v := match_plus D (P.lower X) P.axis P.pole
  rw [e] at d v
  rw [pin_difference,v]
  exact d

theorem price_from_active (H : ActiveForests R D) (h : ∑ v, L.archWeight v = 1)
    (inert : Inertia R D) (P : Pin n L M) (X : Div n L M) (c : Clean D X)
    (a : FiniteH R.embed (P.slot X R)) :
    euler R.len (n+4) a = unitLength R * P.mass * matching D X (univ.erase P.axis) := by
  obtain ⟨u,e⟩ := slot_price (active_source H) h inert P X c
  rw [unique R.len (n+4) a u,match_eq D X c]
  exact e


end Paper
end RimEuler
