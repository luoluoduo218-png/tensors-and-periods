import Axis.Ring
import Axis.Field
import Axis.Small

/-! The all-degree entry points. Neither the trace formula nor a
matching formula for the uncut cycle occurs in the premises. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative

namespace RimEuler
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ} {M : ℝ}
    {R : Complexes n (seam (Gal K)) (level K)}

namespace AllPairs

variable (S : System n (level K)) (I : Book2283 F.spectrum)
   (eq : separatedFormula F) (Z : ZeroCount F)
    (w : WideRule S F.spectrum) (b : Outside n (Gal K))
    (o : Original (restrict S b).diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (u : RimOnly F.spectrum X b)

include eq Z w o u

theorem printed (I : Book2283 F.spectrum)
    (f : ForestTheorem S F.spectrum) (d : EffectiveTheorem S F.spectrum) :
    HasSum (term S X b) (normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim)) := by
  rw [← all_cycle S I eq Z (.inr ⟨(forest_iff _ _).mp f,(effective_iff _ _).mp d⟩) w b o X u]
  exact has_value _ _ _

theorem cones (I : Book2283 F.spectrum) (a : ActiveTheorem S F.spectrum) :
    HasSum (term S X b) (normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim)) := by
  rw [← all_cycle S I eq Z (.inl ((active_iff_full _ _).mp a)) w b o X u]
  exact has_value _ _ _

theorem corollary (A : Corollary65 F)
    (f : ForestTheorem S F.spectrum) (d : EffectiveTheorem S F.spectrum) :
    HasSum (term S X b) (normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim)) :=
  printed S eq Z w b o X u (direct F A) f d

omit u in
theorem with_energy (A : Corollary65 F)
    (f : ForestTheorem S F.spectrum) (d : EffectiveTheorem S F.spectrum)
    (z : zeroOutside X b F) :
    HasSum (term S X b) (normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim)) :=
  corollary S eq Z w b o X ((rim_energy X b Z).mp z) A f d

end AllPairs
end RimEuler
