import ATG.Atlas
import ATG.Corner

/-! Apply the two-argument explicit formula to the actual convolution,
on the nonzero locus of the convolved density. No path-product integral
or additional many-variable explicit formula is required. -/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
variable {A : Seam S G} {c : S} {M : ℝ}

structure Density (A : Seam S G) (r : S) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  time : X → ℝ
  color : X → G
  active : ∀ x, 0 < A.val r (time x) (color x)
  mass : μ.real Set.univ = A.μ r

attribute [instance] Density.meas Density.finite
variable (P : S →+ V) (D : Spectral.Family V Ω)

/-- Exactly the two-seam integral identity of int:explicit-contacts.
c is supported at t ≤ -1, r at 1 ≤ t ≤ M. -/
structure Explicit (T : Atlas A c M) where
  measure : ∀ r, A.cut r → Density A r
  integrable : ∀ r h, window A r 1 M →
    let u := measure r h
    Integrable (fun x => ∑ v, T.β v * T.V v (u.time x) (u.color x)) u.μ
  formula : ∀ r h, window A r 1 M →
    let u := measure r h
    (∫ x, ∑ v, T.β v * T.V v (u.time x) (u.color x) ∂u.μ) = polarized A P D r c

theorem windowConv {a : S} {ρ : ℝ} (h : thin A M ρ a) {r : S} (cv : covers A r a) :
    window A r 1 M := by
  obtain ⟨l,m,g,hl,hm,_,band⟩ := h
  intro x j hx
  obtain ⟨h₁,h₂,_⟩ := band.2.2 _ _ (cv x j hx)
  exact ⟨hl.trans h₁,h₂.trans hm⟩

def makeContact (af : AntiFourier A P D) (s : ℝ) (hs : 0 ≤ s)
    (d : Edge n → S) (cuts : ∀ j ≤ n+1, A.cut (atEdge d j))
    (T : Atlas A (d (close n)) M) (E : Explicit P D T)
    {δ ε ρ : ℝ} (budget : (∑ v, T.β v * ε) ≤ δ)
    (a : S) (narrow : thin A M ρ a) (cv : covers A (convolution A d) a)
    (control : T.controls a ε) :
    Contact s (∏ i, pinCoeffs A d (T.price a) i) (cost A P D s d) (weight A s d) δ := by
  have cut : A.cut (convolution A d) := (massConv A A.μ A.mulμ _ _ cuts).1
  let u := E.measure _ cut
  have win := windowConv narrow cv
  have eq : u.μ.real Set.univ = pathMass A.μ d :=
    u.mass.trans (pathIdent A A.μ A.mulμ _ cuts)
  exact {
    X := u.X
    μ := u.μ
    Place := T.Place
    β := T.β
    βpos := T.βpos
    tests := T.tests a
    V := fun v x => T.V v (u.time x) (u.color x)
    error := fun _ => ε
    point := fun v x => control.2 v _ _ (cv _ _ (u.active x))
    budget := budget
    integrable := E.integrable _ cut win
    scalePos := hs
    pinMass := by rw [pinProd,eq,mul_comm]; rfl
    integral := (costConv A P D af _ _ cuts).trans (congrArg (s * ·) (E.formula _ cut win).symm)
    weighted := by rw [eq]; rfl }

end ATG.Cycle.Fine
