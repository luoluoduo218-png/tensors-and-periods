import Pad.Book
import Pad.Artin

/-! Artin Cor. 6.5 in its integral normalization. Work on a neighborhood
before passing to derivatives. The order used here is the analytic order
of the completed function at a regular zero. -/
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology ATG ATG.Cycle.Fine.Fields
open ATG.Cycle.Fine.Fields.Models
namespace Quantitative

section
variable {G : Type} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {m : ℕ} {a : ℝ} {f : Test G} (ρ : G →* Spectral.Mat m)

def integralF (f : Test G) (s : ℂ) : Spectral.Mat m :=
  fun i j => ∫ p : ℝ × G, Complex.exp ((s-1/2)*p.1) * (f p.2 p.1 : ℂ) *
    (ρ p.2)⁻¹ i j ∂volume.prod (dg G)

theorem integralF_strip (hf : Decay a f) {s : ℂ} (h : |(s-1/2).re| < a) :
    integralF ρ f s = artinMatrix ρ f s := by
  ext i j : 2
  simp only [integralF,inverse_matrix]
  exact (transform_prod ρ hf h i j).2

theorem integralF_jet (hf : Decay a f) (u : ℝ) (n : ℕ) (i j : Fin m) :
    iteratedDeriv n (fun s : ℂ => integralF ρ f s i j) (crit u) =
    iteratedDeriv n (fun s : ℂ => artinMatrix ρ f s i j) (crit u) := by
  have hs : IsOpen {s : ℂ | |(s-1/2).re| < a} :=
    isOpen_lt (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs
      continuous_const
  have hu : crit u ∈ {s : ℂ | |(s-1/2).re| < a} := by
    change |(crit u-1/2).re| < a
    rw [crit,phase]
    simpa using hf.positive
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hs.eventually_mem hu] with s h
  rw [integralF_strip ρ hf h]
end

attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype J] {U : Models K J} (F : Continuation U)

/-- It suffices to retain zeros away from the possible poles at 0 and 1. -/
def IntegralJets (P f : Test (Gal K)) : Prop :=
  ∀ j z (h₀ : z ≠ 0) (h₁ : z ≠ 1), F.Λ j z = 0 →
    ∀ l, l < (F.regular j z h₀ h₁).order.toNat → ∀ i r,
      iteratedDeriv l (fun s : ℂ => integralF (U.rep j) P s i r) z =
      iteratedDeriv l (fun s : ℂ => integralF (U.rep j) f s i r) z

theorem integral_jets_iff {P f : Test (Gal K)} {a b : ℝ}
    (hp : Decay b P) (hf : Decay a f) :
    IntegralJets F P f ↔ MatchJets F P f := by
  constructor
  · intro h j u hu l hl i r
    have hz : crit u ≠ 0 := by
      intro e
      have p := congrArg Complex.re e
      norm_num [crit] at p
    have ho : crit u ≠ 1 := by
      intro e
      have p := congrArg Complex.re e
      norm_num [crit] at p
    rw [← integralF_jet _ hp,← integralF_jet _ hf]
    exact h j (crit u) hz ho hu l hl i r
  · intro h j z h₀ h₁ hz l hl i r
    have e : crit z.im = z := Complex.ext (F.onLine j z h₀ h₁ hz).symm rfl
    generalize e' : z.im = u at e
    subst z
    rw [integralF_jet _ hp,integralF_jet _ hf]
    exact h j u hz l hl i r

def Corollary65 : Prop :=
  ∀ a b c, 0 < a → a < b → 1 ≤ c →
    ∃ k C, WrittenAt (IntegralJets F) a b c k C

theorem corollary_iff : Corollary65 F ↔ Artin65 F := by
  have e (a b c : ℝ) (ha : 0 < a) (hab : a < b) :
      (∃ k C, WrittenAt (IntegralJets F) a b c k C) ↔
      ∃ k C, Interpolate (MatchJets F) a b c k C :=
    exists_congr fun _ => exists_congr fun _ =>
      written_at_iff ha (ha.trans hab) (fun _ _ => integral_jets_iff F)
  exact ⟨fun h a b c ha hab hc => (e a b c ha hab).mp (h a b c ha hab hc),
    fun h a b c ha hab hc => (e a b c ha hab).mpr (h a b c ha hab hc)⟩

theorem book_of_corollary (H : Corollary65 F) : Book2283 F.spectrum :=
  (book_iff _).mpr (volume_of_artin F ((corollary_iff F).mp H))

end Quantitative
