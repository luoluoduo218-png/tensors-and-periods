import ATG.Transform
import ATG.Level

/-! Fill the original fromCuts argument with an actual Division, keeping
its total weight identical at every tolerance. We specialize compact
increments to the half-lines supplied by the interpolation step. -/
set_option autoImplicit false
noncomputable section
open Finset Filter Topology
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
variable (A : Seam S G) {P : S →+ V} (H : Arithmetic (Edge n) P)
    (D : Spectral.Family V Ω) (s : ℝ)

def half (i : Edge n) (d : S) :=
  if i = close n then negative A d else positive A d

def spanTime (n : ℕ) (R : ℝ) := ((n+1:ℕ)+1:ℝ)*(R+1)

theorem commonBand (d : Edge n → S) (hd : ∀ i, half A i (d i)) :
    ∃ R, 1 ≤ R ∧ window A (d (close n)) (-(spanTime n R)) (-1) ∧
      ∀ i, i ≠ close n → window A (d i) 1 R := by
  have ub (i) : ∃ r, i ≠ close n → window A (d i) 1 r := by
    by_cases hi : i = close n
    · exact ⟨0,fun h => (h hi).elim⟩
    have t : positive A (d i) := by simpa [half,hi] using hd i
    obtain ⟨r,hr⟩ := t.2
    exact ⟨r,fun _ => hr⟩
  choose r hr using ub
  obtain ⟨t,ht,h⟩ := widen r
  have c : negative A (d (close n)) := by simpa [half] using hd (close n)
  obtain ⟨L,hL⟩ := c.2
  let R := t + |L| + 1
  have rt : t ≤ R := by unfold R; linarith [abs_nonneg L]
  have ge : 1 ≤ R := by unfold R; linarith [abs_nonneg L]
  refine ⟨R,ge,?_,?_⟩
  · intro x g hx
    obtain ⟨lo,up⟩ := hL _ _ hx
    refine ⟨?_,up⟩
    have h₁ : R + 1 ≤ spanTime n R := by
      unfold spanTime
      exact le_mul_of_one_le_left (by linarith) (by simp; positivity)
    have h₂ : -L ≤ R := by unfold R; linarith [neg_le_abs L]
    linarith
  · intro i hi x g hx
    obtain ⟨lo,up⟩ := hr i hi _ _ hx
    exact ⟨lo,up.trans ((h i).trans rt)⟩

theorem micro (ops : SmoothOps A) (R ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Edge n → S, (∀ i, i ≠ close n → small A R ε (d i)) →
      (∀ j ≤ n+1, A.cut (atEdge d j)) ∧
      ∃ h, Chain A (atEdge d) h (n+1) ∧ covers A (convolution A d) (h (n+1)) ∧
        thin A (spanTime n R) ρ (h (n+1)) := by
  let k := n+1
  let ε := ρ/(3*k+1:ℝ)
  have pos : 0 < ε := by unfold ε; positivity
  have eq : (3*k+1:ℝ)*ε = ρ := mul_div_cancel₀ _ (by positivity)
  have tiny : ε ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨ε,pos,?_⟩
  intro d hd
  have pieces (j) (hj : j ≤ n+1) : small A R ε (atEdge d j) := by
    let i : Fin (n+2) := ⟨j,by omega⟩
    rw [show atEdge d j = d i.castSucc from atPath d i]
    exact hd _ (Fin.castSucc_ne_last i)
  have cuts (j) (hj : j ≤ n+1) : A.cut (atEdge d j) := by
    obtain ⟨_,_,_,_,_,_,r⟩ := pieces j hj
    exact r.1
  obtain ⟨_,h,ch,cov,l,r,g,hl,hr,hdia,band⟩ := chain A ops R ε pos tiny (atEdge d) k pieces
  refine ⟨cuts,h,ch,cov,l,r,g,hl,hr,hdia.trans eq.le,band.1,band.2.1,?_⟩
  intro x u hu
  obtain ⟨a,b,c,height⟩ := band.2.2 x u hu
  refine ⟨a,b,c,height.trans ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

variable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- V1 facts for a *pair* in a fixed band and for finite diagrams.
No path subdivision, weighted estimate or comparison of Euler numbers
occurs in these inputs. -/
structure Inputs (base : Edge n → ℝ) where
  functions : Functions A
  haar : HaarProduct A
  packetIntegral : PacketIntegral A P D
  mass : Mass A
  level : Level G
  explicit : ∀ c M hc hw, TwoSeams P D ((level.places M).atlas A functions c M hc hw)
  frames : ∀ c M hc hw, Frames A H base ((level.places M).atlas A functions c M hc hw)

theorem subdivision {base : Edge n → ℝ} (F : Inputs A H D base)
    (hs : 0 ≤ s) (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (x d : Edge n → S) (hd : ∀ i, half A i (d i)) (δ : ℝ) (hδ : 0 < δ) :
    Division (prev n) (actual A H base) δ x d (cost A P D s d) (weight A s d) := by
  classical
  obtain ⟨R,hr,hc,band⟩ := commonBand A d hd
  have neg : negative A (d (close n)) := by simpa [half] using hd (close n)
  let T := (F.level.places (spanTime n R)).atlas A F.functions _ _ neg.1 hc
  have slots : SourceSlots A H base T := (F.frames _ _ _ _).slots
  let E : Explicit P D T := toExplicit P D F.functions F.mass T (F.explicit _ _ _ _)
  obtain ⟨ρ,u,hρ,h₁,threshold,budget,control⟩ := T.uniform δ hδ
  obtain ⟨ε,he,microLeaf⟩ := micro A F.functions.operations R ρ hρ h₁ n
  apply refineAll (univ.erase (close n)) (fun _ => small A R ε)
    (fun i _ => costLinear A P D s i) (fun i hi => weightLinear A s i (mem_erase.mp hi).1)
  · intro i hi
    have ne := (mem_erase.mp hi).1
    have pos : positive A (d i) := by simpa [half,ne] using hd i
    exact F.functions.partition _ _ _ hr he pos.1 (band i ne)
  · intro v hv same y
    have eq := same (close n) (by simp)
    obtain ⟨cuts,h,ch,cv,th⟩ := microLeaf v (fun i hi => hv i (by simp [hi]))
    have ctrl := control _ th
    obtain ⟨need,top⟩ := slots y v h eq neg.1 hc cuts ch.first ch.cuts ⟨ρ,hρ,threshold,th⟩ ctrl.1
    obtain ⟨t,pt,wide⟩ := widen need
    obtain ⟨U,laws⟩ := top t pt wide
    apply leaf D s T normal base _ y v h ch ctrl.1 U laws
    have contact (c : S) (eq : v (close n) = c) (L : Atlas A c (spanTime n R))
        (E' : Explicit P D L) (b : (∑ w, L.β w * u) ≤ δ) (z : L.controls (h (n+1)) u) :
        Nonempty (Contact s (∏ i, pinCoeffs A v (L.price (h (n+1))) i)
          (cost A P D s v) (weight A s v) δ) := by
      subst c
      exact ⟨makeContact P D (F.packetIntegral.reverse F.functions F.mass F.haar)
        s hs v cuts L E' b _ th cv z⟩
    exact Classical.choice (contact _ eq T E budget ctrl)

theorem fine {base : Edge n → ℝ} (F : Inputs A H D base)
    (hs : 0 ≤ s) (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (x d : Edge n → S) (hd : ∀ i, half A i (d i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∃ w, w ≤ B ∧
      Division (finRotate (n+3)).symm (fun u => H.chi (widths base (src A) (incoming A) u) u)
        δ x d (s * (massTerm (src A) (incoming A) d - D.series (n+1) (packet P d))) w := by
  refine ⟨weight A s d,mul_nonneg hs (prod_nonneg ?_),fun δ hp =>
    ⟨weight A s d,le_rfl,subdivision A H D s F hs normal x d hd δ hp⟩⟩
  intro i _
  have pos : positive A (d i.castSucc) := by
    simpa [half,close,Fin.castSucc_ne_last] using hd i.castSucc
  exact A.mass pos.1

/-- Equation (11), before interpolation. The base point x is entirely free. -/
theorem upper {base : Edge n → ℝ} (F : Inputs A H D base)
    (hs : 0 ≤ s) (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (x d : Edge n → S) (hd : ∀ i, half A i (d i)) :
    box H.correction x d ≤ -(s * D.series (n+1) (packet P d)) := by
  obtain ⟨B,nn,all⟩ := fine A H D s F hs normal x d hd
  by_contra! h
  let δ := (box H.correction x d + s * D.series (n+1) (packet P d)) / (B+1)
  have pos : 0 < B+1 := by linarith
  have pd : 0 < δ := div_pos (by linarith) pos
  have eq : δ * (B+1) = box H.correction x d + s * D.series (n+1) (packet P d) :=
    div_mul_cancel₀ _ pos.ne'
  obtain ⟨w,hw,certificate⟩ := all δ pd
  have a : box (actual A H base) x d ≤ cost A P D s d + δ*w :=
    certificate.bound (predecessor (n+2))
  rw [expand A H D s normal,cost] at a
  linarith only [a,eq,pd,mul_le_mul_of_nonneg_left hw pd.le]

theorem formula {base : Edge n → ℝ} (F : Inputs A H D base)
    (hs : 0 ≤ s) (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (good : Edge n → S → Prop)
    (interpolate : ∀ i z, ∃ y, good i y ∧ P y = P z)
    (truncate : ∀ i y, good i y → ∃ f : ℕ → S, (∀ k, half A i (f k)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, ‖P (y - f k)‖ ≤ e k)
    (w : Edge n → ℝ) (x : Edge n → S) :
    H.chi w x = s * (matchingValue n D w (packet P x) -
      ∑' z, (List.ofFn (fun i : Edge n =>
        if i = 0 then Matrix.conjTranspose (D.A z (P (x i.rev)))
        else D.A z (P (x i.rev)))).prod.trace.re) :=
  fromCuts H D s normal good (half A) interpolate truncate base (src A) (incoming A)
    (fine A H D s F hs normal) w x

end ATG.Cycle.Fine
