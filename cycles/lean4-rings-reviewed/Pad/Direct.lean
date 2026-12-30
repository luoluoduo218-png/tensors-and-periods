import Pad.Corollary
import Pad.Order

/-! The short route. It never passes to derivative limits and does not
need the converse comparison at zeros away from the line. -/
set_option autoImplicit false
noncomputable section
open NumberField ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open ATG.Cycle.Fine.Fields.Models
namespace Quantitative

theorem WrittenAt.map {G : Type} {R S : Test G → Test G → Prop}
    {a b c : ℝ} {k : ℕ} {C : ℕ → ℝ}
    (h : WrittenAt R a b c k C) (m : ∀ P f, R P f → S P f) :
    WrittenAt S a b c k C := by
  intro T E he f sm fin
  obtain ⟨P,p,w⟩ := h T E he f sm fin
  exact ⟨P,p,m P f w⟩

attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} (F : Models.Continuation U)

theorem same_integrand (f : Test (Gal K)) (z : F.Occurrence) :
    bookFourier F.spectrum f z = integralF (U.rep z.1) f (crit z.2.1) := by
  ext i j : 2
  simp only [integralF,bookFourier,crit,phase,Continuation.spectrum,
    mul_comm (_ : ℂ) (Complex.exp _)]

theorem at_occurrence (P f : Test (Gal K)) (h : IntegralJets F P f) :
    BookMatch F.spectrum P f := by
  intro z
  have hz : crit z.2.1 ≠ 0 := by
    intro e
    have p := congrArg Complex.re e
    norm_num [crit] at p
  have ho : crit z.2.1 ≠ 1 := by
    intro e
    have p := congrArg Complex.re e
    norm_num [crit] at p
  rw [same_integrand,same_integrand]
  ext i r : 2
  simpa only [iteratedDeriv_zero] using
    h z.1 (crit z.2.1) hz ho (F.vanishes z) 0 (Nat.zero_lt_of_lt z.2.2.isLt) i r

theorem direct (h : Corollary65 F) : Book2283 F.spectrum := by
  intro a b c ha ha' hb hc
  obtain ⟨k,C,I⟩ := h a b c ha (ha'.trans hb) hc
  exact ⟨k,C,I.map (at_occurrence F)⟩

theorem book_padding (H : Book2283 F.spectrum) :
    ∃ j c, 0 ≤ c ∧ ∀ Z : ZeroCount F, ∀ i ≥ j,
      ∃ T : Padding (Z.space i), T.C = c :=
  on_all_levels ((book_iff _).mp H)

theorem corollary_padding (H : Corollary65 F) :
    ∃ j c, 0 ≤ c ∧ ∀ Z : ZeroCount F, ∀ i ≥ j,
      ∃ T : Padding (Z.space i), T.C = c :=
  book_padding F (direct F H)

end Quantitative
