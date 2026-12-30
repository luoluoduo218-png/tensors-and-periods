import ATG.Polar

/-! Evaluation of the two cubes at the *same* top twist.
No slot length or guard inequality is used in either computation. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
variable (A : Seam S G) {P : S →+ V} (H : Arithmetic (Edge n) P)
    (D : Spectral.Family V Ω) (s : ℝ)

def actual (b : Edge n → ℝ) (x : Edge n → S) :=
  H.chi (widths b (src A) (incoming A) x) x

theorem mixed_affine {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Bool) → ℝ)
    (t : ℝ) (hf : ∀ u, f u = t * g u + h u) : mixed f = t * mixed g + mixed h := by
  simp only [mixed,hf,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem expand (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (b : Edge n → ℝ) (x d : Edge n → S) :
    box (actual A H b) x d = s * massTerm (src A) (incoming A) d + box H.correction x d := by
  let model' := model (prev n) (widths b (src A) (incoming A) x)
    (fun i => src A i (d i)) (fun i => incoming A i (d (prev n i)))
    (fun i u => energy D (P (if u then x i + d i else x i)))
  have h (u) : actual A H b (vertex x d u) =
      s * model' u + H.correction (vertex x d u) := by
    unfold actual
    have e : ∀ w z, H.chi w z = H.model w (packet P z) + H.correction z := H.data.shift
    rw [e,normal,matchingCorners]
  have hm : mixed model' = massTerm (src A) (incoming A) d :=
    allocations _ (predecessor (n+2)) _ _ _ _
  exact (mixed_affine _ _ _ _ h).trans (by rw [hm]; rfl)

theorem shift (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (b b' : Edge n → ℝ) (x d : Edge n → S) :
    box (actual A H b) x d = box (actual A H b') x d := by
  rw [expand A H D s normal, expand A H D s normal]

def fixed (x d : Edge n → S) := Function.update x (close n) (x (close n) + d (close n))
def path (d : Edge n → S) := Function.update d (close n) 0
def corner (x d : Edge n → S) (u : Edge n → Bool) := vertex (fixed x d) (path d) u

theorem atTopCorner (x d : Edge n → S) :
    corner x d (fun _ => true) = vertex x d (fun _ => true) := by
  funext i
  by_cases hi : i = close n
  · subst i; simp [corner,fixed,path,vertex]
  simp [corner,fixed,path,vertex,hi]

theorem sameSeams (x d : Edge n → S) (u : Edge n → Bool) :
    corner x d (toggle (close n) u) = corner x d u := by
  funext i
  by_cases hi : i = close n
  · subst i; simp [corner,path,vertex]
  simp [corner,vertex,toggle,hi]

def pinBase (b : Edge n → ℝ) (q : ℝ) (i : Edge n) :=
  b i - if i = close n then q else 0

def pinWidth (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ)
    (u : Edge n → Bool) (i : Edge n) :=
  widths (pinBase b q) (src A) (incoming A) (corner x d u) i +
    if i = close n ∧ u i then q else 0

theorem commonTop (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ) :
    pinWidth A b x d q (fun _ => true) =
      widths b (src A) (incoming A) (vertex x d (fun _ => true)) := by
  funext i
  unfold pinWidth
  rw [atTopCorner]
  by_cases hi : i = close n <;> simp [widths,pinBase,hi]
  ring

def pinCube (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ) (u : Edge n → Bool) :=
  H.chi (pinWidth A b x d q u) (corner x d u)

def incomingPin (d : Edge n → S) (i : Edge n) :=
  incoming A i (path d (prev n i))

def pinEnergy (x d : Edge n → S) (i : Edge n) (u : Bool) :=
  energy D (P (if u then fixed x d i + path d i else fixed x d i))

theorem pinCorner (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ) (u : Edge n → Bool) :
    matchingValue n D (pinWidth A b x d q u) (packet P (corner x d u)) =
    model (prev n) (widths (pinBase b q) (src A) (incoming A) (fixed x d))
      (pinCoeffs A d q) (incomingPin A d) (pinEnergy (P := P) D x d) u := by
  unfold matchingValue model term
  apply sum_congr rfl
  intro M _
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ M
  · simp only [h,if_true,pinEnergy,packet,corner,vertex,energy]
  by_cases k : prev n i ∈ M
  · simp only [prev] at k
    simp only [prev,h,k,if_true,if_false]
  simp only [← show prev n = (finRotate (n+3)).symm from rfl,h,k,if_false,
    Bool.false_eq_true,add_zero]
  have aux : (if u i then src A i (path d i) else 0) +
      (if i = close n ∧ u i then q else 0) = if u i then pinCoeffs A d q i else 0 := by
    by_cases hi : i = close n
    · subst i; simp [path,pinCoeffs]
    simp [path,pinCoeffs,hi,src]
  rw [← aux]
  unfold pinWidth widths corner vertex incomingPin
  change _ + _ + incoming A i (if u (prev n i) then _ else _) + _ = _
  cases h₁ : u i <;> cases h₂ : u (prev n i) <;>
    simp only [← show prev n = (finRotate (n+3)).symm from rfl,h₁,h₂,if_true,if_false,
      Bool.false_eq_true,map_add] <;> ring


theorem pinValue (normal : ∀ w v, H.model w v = s * matchingValue n D w v)
    (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ) :
    mixed (pinCube A H b x d q) = s * (pathMass A.μ d * q) := by
  let m := model (prev n) (widths (pinBase b q) (src A) (incoming A) (fixed x d))
    (pinCoeffs A d q) (incomingPin A d) (pinEnergy (P := P) D x d)
  have eq (u) : pinCube A H b x d q u = s * m u + H.correction (corner x d u) := by
    have e : ∀ w z, H.chi w z = H.model w (packet P z) + H.correction z := H.data.shift
    rw [pinCube,e,normal,pinCorner]
  have zero : mixed (fun u => H.correction (corner x d u)) = 0 :=
    absent _ (close n) (fun u => congrArg _ (sameSeams x d u))
  have hpin : incomingPin A d ((prev n).symm (close n)) = 0 := by
    unfold incomingPin
    rw [Equiv.apply_symm_apply,path,Function.update_self,map_zero]
  have val : mixed m = ∏ i, pinCoeffs A d q i := pinned _ (predecessor (n+2)) _ _ _ _ _ hpin
  rw [mixed_affine _ _ _ _ eq,val,pinProd,zero,add_zero]

end ATG.Cycle.Fine
