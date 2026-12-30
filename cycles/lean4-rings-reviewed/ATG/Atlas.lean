import ATG.Tests
import ATG.Polar

/-! Uniformize the raw two-edge chart tests on a fixed compact band.
The atlas is for one closing edge c, before a path, a box or a mesh
has been chosen. It contains no bound on a supremum or on an Euler number. -/
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (A : Seam S G)

def thin (M ρ : ℝ) (a : S) : Prop :=
  ∃ l r g, 1 ≤ l ∧ r ≤ M ∧ r-l ≤ ρ ∧ ribbon A a l r ρ g

/-- Raw data after the V1 change to signed real coordinates and to
nonzero orbit shifts. K and gap are bounds for a *fixed* band. -/
structure Atlas (c : S) (M : ℝ) where
  Place : Type
  [places : Fintype Place]
  β : Place → ℝ
  βpos : ∀ v, 0 ≤ β v
  V : Place → ℝ → G → ℝ
  nn : ∀ v x g, x ∈ Set.Icc 1 M → 0 ≤ V v x g
  regular : ∀ v g, ContinuousOn (fun x => V v x g) (Set.Icc 1 M)
  tests : S → Place → Set ℝ
  K : ℝ
  gap : ℝ
  radius : ℝ
  hk : 0 < K
  hg : 0 < gap
  hr : 0 < radius
  read : ∀ ρ, 0 < ρ → ρ < radius → 6*(K*ρ) < gap →
    ∀ a, thin A M ρ a → ∀ v, ∀ t ∈ tests a v, ∃ x g, 0 < A.val a x g ∧
      (Nonempty (AtInfinity t (V v x g) ρ K gap) ∨ Nonempty (AtPrime t (V v x g) ρ K))

attribute [instance] Atlas.places
variable {A} {c : S} {M : ℝ}

namespace Atlas
variable (T : Atlas A c M)

def duration (a : S) (v : T.Place) := sSup (insert 0 (T.tests a v))
def price (a : S) := ∑ v, T.β v * T.duration a v
def admissible (a : S) : Prop := ∀ v, BddAbove (insert 0 (T.tests a v))

theorem pays {a : S} (h : T.admissible a) (v : T.Place) :
    0 ≤ T.duration a v ∧ ∀ t ∈ T.tests a v, t ≤ T.duration a v :=
  ⟨le_csSup (h v) (Set.mem_insert _ _),
    fun _ ht => le_csSup (h v) (Set.mem_insert_of_mem _ ht)⟩

def controls (a : S) (ε : ℝ) : Prop :=
  T.admissible a ∧ ∀ v x g, 0 < A.val a x g →
    ∀ t ∈ insert 0 (T.tests a v), t ≤ T.V v x g + ε

theorem modulus [Finite G] (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ v g x y, x ∈ Set.Icc 1 M → y ∈ Set.Icc 1 M →
        |x-y| ≤ ρ → |T.V v x g - T.V v y g| ≤ ε := by
  apply eventually_all.mpr
  intro v
  apply eventually_all.mpr
  intro g
  obtain ⟨r,hr,u⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (T.regular v g)) ε he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ρ hρ
  intro x y hx hy hxy
  simpa only [Real.dist_eq] using u x hx y hy (by
    rw [Real.dist_eq]; exact hxy.trans (le_of_lt hρ))

theorem uniform [Finite G] (δ : ℝ) (hd : 0 < δ) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < T.radius ∧ (∑ v, T.β v * ε) ≤ δ ∧
        ∀ a, thin A M ρ a → T.controls a ε := by
  let B := ∑ v, T.β v
  have hb : 0 ≤ B := sum_nonneg fun v _ => T.βpos v
  let ε := δ / (B+1)
  have he : 0 < ε := div_pos hd (by linarith)
  have budget : (∑ v, T.β v * ε) ≤ δ := by
    rw [← sum_mul]
    change B*ε ≤ δ
    have eq : ε*(B+1) = δ := div_mul_cancel₀ _ (by linarith)
    linarith
  let C := T.K/2 + 3*T.K/T.gap^2
  have cont : Tendsto (fun r : ℝ => T.K*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul T.K
  have ok : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ ρ < T.radius ∧
      6*(T.K*ρ) < T.gap ∧ C*(T.K*ρ) < ε/2 ∧ T.K*ρ < ε/2 := by
    have h₁ := (cont.const_mul 6).eventually (gt_mem_nhds (by simpa using T.hg : 6*0 < T.gap))
    have h₂ := (cont.const_mul C).eventually (gt_mem_nhds (by simpa using half_pos he : C*0 < ε/2))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds T.hr),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),h₁,h₂,
      cont.eventually (gt_mem_nhds (half_pos he))] with ρ p r b g u v
    exact ⟨p,le_of_lt b,r,g,u,v⟩
  obtain ⟨ρ,⟨p,r,b,g,u,v⟩,modu⟩ := (ok.and (T.modulus _ (half_pos he))).exists
  refine ⟨ρ,ε,p,r,b,budget,?_⟩
  intro a ha
  have raw := T.read ρ p b g a ha
  obtain ⟨l,m,color,hl,hm,diam,band⟩ := ha
  have point (w : T.Place) (y : ℝ) (j : G) (hy : 0 < A.val a y j) :
      ∀ t ∈ insert 0 (T.tests a w), t ≤ T.V w y j + ε := by
    obtain ⟨y₁,y₂,hyj,_⟩ := band.2.2 y j hy
    have memy : y ∈ Set.Icc 1 M := ⟨hl.trans y₁,y₂.trans hm⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact add_nonneg (T.nn _ _ _ memy) he.le
    obtain ⟨x,i,hx,obs⟩ := raw w t ht
    obtain ⟨x₁,x₂,hxi,_⟩ := band.2.2 x i hx
    have memx : x ∈ Set.Icc 1 M := ⟨hl.trans x₁,x₂.trans hm⟩
    have diff := le_of_abs_le (modu w i x y memx memy (by
      rw [abs_sub_le_iff]; constructor <;> linarith))
    rw [show j = i from hyj.trans hxi.symm]
    rcases obs with t₁ | t₂
    · have h : t ≤ T.V w x i + C*(T.K*ρ) := (Classical.choice t₁).estimate (mul_pos T.hk p) g
      exact (h.trans (add_le_add_left u.le _)).trans (by linarith only [diff])
    · exact (((Classical.choice t₂).estimate T.hk.le).trans
        (add_le_add_left v.le _)).trans (by linarith only [diff])
  refine ⟨fun w => ?_,point⟩
  by_cases h : (T.tests a w).Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨y,j,hy,_⟩ := raw w t ht
    exact ⟨_,fun _ ht' => point w y j hy _ ht'⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

end Atlas
end ATG.Cycle.Fine
