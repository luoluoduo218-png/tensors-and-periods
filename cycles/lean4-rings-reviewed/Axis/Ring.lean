import Axis.Clean
import Axis.Three
import Axis.Energy

/-! Main number-field statement. Every pair is present, all
off-rim profiles may have arbitrary thickness with zero packet,
and no extra scale or equality of Euler characteristics is required. -/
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
variable (S : System n (level K))

theorem all_cycle (I : Book2283 F.spectrum) (eq : separatedFormula F) (Z : ZeroCount F)
    (s : Sources S F.spectrum) (w : WideRule S F.spectrum)
    (b : Outside n (Gal K))
    (o : Original (restrict S b).diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (u : RimOnly F.spectrum X b) :
    atAll S X b = normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim) := by
  obtain ⟨c,hb⟩ := (rim_iff _ _ _).mp u
  have h := arch_total (K:=K)
  obtain ⟨k,C,t⟩ := ((book_iff _).mp I).fixed
  have d := core_data b h w s X.chord hb c
  have g := Rebase.frame 0 (fee b) (restrict S b) o.frame
  have v : SlotBridge.Volume (core S b X.chord).diagram F.spectrum :=
    ⟨core_inertia b X.chord h w hb c,Rebase.frame X.chord (chordCharge X.chord) (pull S b) g⟩
  have z := cycle_of_volume eq Z (index k) (t.onLevel Z) _ (normalization_nn S)
       ((order_free _).mpr d) v M (clear b X) rfl
  rw [read_width b h] at z
  rw [← read_euler,value_identity b X u,widths_eq]
  exact z

theorem all_artin (I : Corollary65 F) (eq : separatedFormula F) (Z : ZeroCount F)
    (s : Sources S F.spectrum) (w : WideRule S F.spectrum)
    (b : Outside n (Gal K))
    (o : Original (restrict S b).diagram (functions_spec (Gal K)))
    (X : Div n (level K) M) (u : RimOnly F.spectrum X b) :
    atAll S X b = normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim) :=
  all_cycle S (direct F I) eq Z s w b o X u

theorem all_triangle (S : System 0 (level K)) (I : Book2283 F.spectrum)
    (eq : separatedFormula F) (Z : ZeroCount F) (s : Sources S F.spectrum) (w : WideRule S F.spectrum)
    (b : Outside 0 (Gal K))
    (o : Original (restrict S b).diagram (functions_spec (Gal K)))
    (X : Div 0 (level K) M) :
    atAll S X b = normalization S *
      (matching F.spectrum X b univ - traceSum F.spectrum X.rim) := by
  refine all_cycle S I eq Z s w b o X ((rim_iff _ _ _).mpr ⟨?_,?_⟩)
  · exact clean_zero _ (triangle_chord X)
  · intro e
    have := e.property
    have a := e.val.1.isLt
    have b' := e.val.2.isLt
    omega


end AllPairs
end RimEuler
