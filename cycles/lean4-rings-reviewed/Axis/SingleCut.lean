import Axis.Calibration

/-! First compute one actual cone using the forest theorem twice on
the star. This recovers the effective deletion in L9459–9477 for
any graph in which the removal of one vertex leaves a forest. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (h : ∑ v, L.archWeight v = 1) (u : UnitSections S)
    (a : ActiveForests S D) (X : Div n L M) (b : Outside n G) (p : Pin n L M)

include h u a

theorem compare_stars :
    let Y := spokes X b p.axis
    let c := extraStar X b p.axis
    atAll S Y c - atAll S (p.lower Y) c = normalization S * p.mass := by
  intro Y c
  have f : ForestRR S D := forest_from_active h u a
  have g : Graph.forest (gamma D Y c) := Graph.centered (graph_simple _ _ _) (centered X b D _)
  have g' : Graph.forest (gamma D (p.lower Y) c) := by rwa [cut_graph]
  rw [f Y c g,f _ c g',← mul_sub,cut_value,star_one X b D p.axis h,mul_one]

theorem actual_cone (g : Graph.forest (Graph.subgraph (gamma D X b) (univ.erase p.axis))) :
    ∃ d : FiniteH S.embed (p.slot X (restrict S b).diagram),
      euler S.len (n+4) d = normalization S * p.mass * matching D X b (univ.erase p.axis) := by
  obtain ⟨r,t⟩ := a (some p) X b
  have z := centered X b D p.axis
  obtain ⟨e,v⟩ := t (spokes X b p.axis) (extraStar X b p.axis) (keep_all X b p)
    (by rw [active,Graph.erase_center z]
        exact ⟨by simp [Graph.simple],by simp⟩)
  have price : normalization S * p.mass = r := by
    rw [active,star_one X b D p.axis h,mul_one] at v
    exact (compare_stars h u a X b p).symm.trans
      ((some_value (restrict S _).diagram e).symm.trans v)
  obtain ⟨d,w⟩ := t X b ⟨fun _ _ => rfl,fun _ _ => rfl⟩ g
  exact ⟨d,by rw [price]; exact w⟩

theorem effective (g : Graph.forest (Graph.subgraph (gamma D X b) (univ.erase p.axis))) :
    atAll S X b - atAll S (p.lower X) b =
      normalization S * p.mass * matching D X b (univ.erase p.axis) := by
  obtain ⟨d,w⟩ := actual_cone h u a X b p g
  exact (pin_difference (restrict S b).diagram p X d).symm.trans w

theorem deletion_from_active : DeletionRR S D := by
  intro m Y c i P e g
  let p : Pin n L m := ⟨i,P,e⟩
  have r := effective h u a (Paper.plus Y i P) c p g
  have low : p.lower (Paper.plus Y i P) = Y := by
    refine twist_ext (fun j v => ?_) (congrFun (p.same_rim _)) (congrFun (p.same_chord _))
    simp [Pin.lower,Pin.piece,Piece.lower,Piece.pole,Paper.plus,p]
  rw [low,show p.axis = i from rfl,match_plus] at r
  exact r

end AllPairs
end RimEuler
