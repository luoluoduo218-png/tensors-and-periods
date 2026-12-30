import Axis.Coordinates

/-! Three independent implications on the actual full graph. For the
printed results we need no inertia, no slot finiteness and no numerical
scale supplied separately. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : System n L} {D : Spectrum G Ω}

variable (b : Outside n G) (y : Fin n → Signed G) (h : ∑ v, L.archWeight v = 1)
    (hb : Silent D b) (cy : Background.Null D y)
    (f : ForestRR S D) (d : DeletionRR S D)

include d h in
theorem direct_width (X : Div n L M) (u : RimOnly D X b) :
    atAll S X b = χ (core S b X.chord).diagram (adjusted X b) X.rim := by
  obtain ⟨c,t⟩ := (rim_iff _ _ _).mp u
  have a := independent d X b (Y:=canonical b X.chord M (adjusted X b) X.rim)
    rfl (canonical_chords _ _ _ _ _).symm (fun i _ => breaks b X u i)
  rw [canonical_defect _ _ _ _ _ t c h,defect,value_identity _ _ u] at a
  exact (sub_left_inj.mp a).symm

include f in
theorem direct_forest (X : Div n L M) (u : RimOnly D X b)
    (i : Edge n) (z : D.fourier (X.rim i) = 0) :
    atAll S X b = normalization S * matching D X b univ :=
  f X b (missing b X u i z)

include hb cy h

include d in
theorem as_width (X : Div n L M) (hc : X.chord = 0) :
    (core S b y).diagram.euler (L.atBand M X) =
      χ (core S b y).diagram (fullWidth L M X) X.rim := by
  let Y := put b (Background.put y X)
  have ch : Y.chord = y := by simp [Y,put,Background.put,Rebase.put,hc]
  have u : RimOnly D Y b := (rim_iff _ _ _).mpr ⟨fun j => by rw [ch]; exact cy j,hb⟩
  have w : adjusted Y b = fullWidth L M X := by
    rw [widths_eq,read b h,Background.keep_width y h,width_full hc]
  have a := direct_width b h d Y u
  rw [ch,w] at a
  change atDiv (Background.pull y (pull S b)).diagram X = _
  rw [Background.at_pull,reference]
  exact a

include d in
theorem as_unary (v : Edge n → ℝ) (x : Edge n → Signed G) (i : Edge n) (t : ℝ) :
    χ (core S b y).diagram (Function.update v i t) x - χ (core S b y).diagram v x =
      normalization S * Quantitative.intrinsic D (Function.update v i t) x -
      normalization S * Quantitative.intrinsic D v x := by
  have a := independent d (canonical b y 0 v x) b
    (Y:=canonical b y 0 (Function.update v i t) x) rfl rfl
    (fun j _ => breaks _ _ (on_rim b y 0 v x hb cy) j)
  rw [canonical_defect _ _ _ _ _ hb cy h,canonical_defect _ _ _ _ _ hb cy h] at a
  linarith

include f in
theorem as_forest (v : Edge n → ℝ) (x : Edge n → Signed G)
    (i : Edge n) (z : D.fourier (x i) = 0) :
    χ (core S b y).diagram v x = normalization S * Quantitative.intrinsic D v x := by
  have u := on_rim (L:=L) b y 0 v x hb cy
  have a := direct_forest b f _ u i z
  rw [canonical_value,value_identity _ _ u,width_canonical _ _ _ _ _ h] at a
  exact a

include f d in
theorem from_print : Quantitative.EulerData (core S b y).diagram D (normalization S) where
  widths _ X := as_width b y h hb cy d X
  unary := as_unary b y h hb cy d
  forest := as_forest b y h hb cy f

end AllPairs
end RimEuler
