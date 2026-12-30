import ATG.OneSided
import ATG.Fields

/-! Polarization at every cutoff on a fixed field. Time-diagonal terms
include the conductor and the common archimedean counterterm. Their
coefficients are independent of the profile. The only spectral input
in this file is an identity for a single profile. -/
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Seam S G} {M : ℝ} {a c : S}

def stepSize (n : ℕ) := ((n:ℝ)+1)⁻¹

theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity
theorem step_le (n : ℕ) : stepSize n ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

namespace Places

variable (p : Places G) (A : Seam S G)

def sameTime (b : G → G → ℝ) (a : S) (y : ℝ × G) :=
  Real.exp y.1 * ∑ j, b y.2 j * A.val a y.1 j

def row (b : G → G → ℝ) (n : ℕ) (a : S) (y : ℝ × G) :=
  sameTime A b a y + ∑ v, p.β v * (p.chart v).pastValue A a (stepSize n) y.1 y.2

def potential (c : S) (y : ℝ × G) :=
  ∑ v, p.β v * (p.chart v).value A c y.1 y.2

def selfTerm (b : G → G → ℝ) (n : ℕ) (a : S) :=
  ∫ y, p.row A b n a y ∂ambient A a

variable {A}
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem row_add (F : Functions A) (mass : Mass A) (ha : A.cut a) (hc : A.cut c)
    (b : G → G → ℝ) (n : ℕ) (y : ℝ × G) :
    p.row A b n (a+c) y = p.row A b n a y + p.row A b n c y := by
  simp only [row,sameTime,F.add,Chart.past_add F mass ha hc _ (step_pos n),mul_add,
    sum_add_distrib]
  ring

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem onLater (F : Functions A) (hc : A.cut c) (wc : window A c (-M) (-1))
    (b : G → G → ℝ) (n : ℕ) (y : ℝ × G) (hy : 1 ≤ y.1) :
    p.row A b n c y = p.potential A c y := by
  have z (i) : A.val c y.1 i = 0 := by
    apply le_antisymm _ (F.nn _ hc _ _)
    by_contra! h
    linarith [(wc _ _ h).2]
  simp [row,sameTime,z,potential,Chart.past_full F hc wc _ _ hy (step_le n)]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem onEarlier (F : Functions A) (ha : A.cut a) (wa : window A a 1 M)
    (b : G → G → ℝ) (n : ℕ) (y : ℝ × G) (hy : y.1 ≤ -1) :
    p.row A b n a y = 0 := by
  have z (i) : A.val a y.1 i = 0 := by
    apply le_antisymm _ (F.nn _ ha _ _)
    by_contra! h
    linarith [(wa _ _ h).1]
  simp [row,sameTime,z,Chart.past_empty F ha wa _ _ hy (step_pos n)]

theorem cross (F : Functions A) (mass : Mass A) (ha : A.cut a) (hc : A.cut c)
    (sumCut : A.cut (a+c)) (wa : window A a 1 M) (wc : window A c (-M) (-1))
    (b : G → G → ℝ) (n : ℕ)
    (ia : Integrable (p.row A b n a) (ambient A a))
    (ic : Integrable (p.row A b n c) (ambient A c)) :
    p.selfTerm A b n (a+c) - p.selfTerm A b n a - p.selfTerm A b n c =
      ∫ z : activeSet A a, p.potential A c z.val ∂weightedMeasure A a := by
  have i : Integrable (p.potential A c) (ambient A a) :=
    (embedded F ha).integrable_map_iff.mpr
      (atlas_integrable F mass (p.atlas A F c M hc wc) a ha wa)
  have l : p.row A b n (a+c) =ᵐ[ambient A a] p.row A b n a + p.potential A c := by
    filter_upwards [active_ae F ha] with y hy
    rw [p.row_add F mass ha hc,p.onLater F hc wc b n y (wa _ _ hy).1]
    rfl
  have r : p.row A b n (a+c) =ᵐ[ambient A c] p.row A b n c := by
    filter_upwards [active_ae F hc] with y hy
    rw [p.row_add F mass ha hc,p.onEarlier F ha wa b n y (wc _ _ hy).2,zero_add]
  have eq : (∫ y, p.potential A c y ∂ambient A a) =
      ∫ z : activeSet A a, p.potential A c z.val ∂weightedMeasure A a :=
    (embedded F ha).integral_map _
  unfold selfTerm
  rw [ambient_add F ha hc sumCut,integral_add_measure ((ia.add i).congr l.symm) (ic.congr r.symm),
    integral_congr_ae l, integral_congr_ae r,← eq]
  simp only [Pi.add_apply,integral_add ia i]
  ring

end Places

/-- A one-profile input, in position space with oriented prime powers
and a cutoff on the archimedean term. b is the matrix of time-diagonal
terms, including the cutoff-dependent scalar, at a common Galois level.
Constructing this input for actual Artin zeros is a separate theorem. -/
structure Profile (A : Seam S G) (P : S →+ V) (D : Spectral.Family V Ω) (L : Level G) where
  add : ∀ {a c}, A.cut a → A.cut c → A.cut (a+c)
  b : ℕ → G → G → ℝ
  integrable : ∀ M a, A.cut a → window A a (-M) M → ∀ n,
    Integrable ((L.places M).row A (b n) n a) (ambient A a)
  single : ∀ M a, A.cut a → window A a (-M) M →
    Tendsto (fun n => (L.places M).selfTerm A (b n) n a) atTop
      (𝓝 (A.μ a * A.ν a - energy D (P a)))

theorem Profile.polarize {P : S →+ V} {D : Spectral.Family V Ω} {L : Level G}
    (R : Profile A P D L) (F : Functions A) (mass : Mass A)
    (c : S) (M : ℝ) (hc : A.cut c) (wc : window A c (-M) (-1)) :
    TwoSeams P D ((L.places M).atlas A F c M hc wc) := by
  intro a ha wa
  have hsum := R.add ha hc
  have u : window A a (-M) M := by
    intro x g h
    obtain ⟨l,r⟩ := wa _ _ h
    exact ⟨by linarith,r⟩
  have v : window A c (-M) M := by
    intro x g h
    obtain ⟨l,r⟩ := wc _ _ h
    exact ⟨l,by linarith⟩
  have w : window A (a+c) (-M) M := by
    intro x g h
    rw [F.add] at h
    rcases lt_or_ge 0 (A.val a x g) with h' | h'
    · exact u _ _ h'
    exact v _ _ (by linarith)
  have limit := ((R.single _ _ hsum w).sub (R.single _ _ ha u)).sub (R.single _ _ hc v)
  have eq (n : ℕ) := (L.places M).cross F mass ha hc hsum wa wc (R.b n) n
    (R.integrable M _ ha u n) (R.integrable M _ hc v n)
  simp_rw [eq] at limit
  have e := tendsto_nhds_unique tendsto_const_nhds limit
  refine e.trans ?_
  rw [polarized,map_add A.μ,map_add A.ν]
  ring

end ATG.Cycle.Fine
