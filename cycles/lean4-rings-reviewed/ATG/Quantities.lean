import ATG.GuardPath
import ATG.Refine

/-! The cost and weight of a box. The last edge has the opposite
orientation, so its two endpoint masses are interchanged. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev close (n : ℕ) : Edge n := Fin.last (n+2)
abbrev prev (n : ℕ) := (finRotate (n+3)).symm
def atEdge (d : Edge n → S) (i : ℕ) : S := if h : i < n+3 then d ⟨i,h⟩ else 0

theorem atPath (d : Edge n → S) (i : Fin (n+2)) : atEdge d i = d i.castSucc := by
  rw [atEdge,dif_pos (by omega)]
  rfl

variable (A : Seam S G)
def src (i : Edge n) := if i = close n then A.ν else A.μ
def dst (i : Edge n) := if i = close n then A.μ else A.ν
def incoming (i : Edge n) := dst A (prev n i)

def pathMass (m : S →+ ℝ) (d : Edge n → S) :=
  ∏ i : Fin (n+2), m (d i.castSucc)

def pinCoeffs (d : Edge n → S) (q : ℝ) (i : Edge n) :=
  if i = close n then q else A.μ (d i)

theorem pinProd (d : Edge n → S) (q : ℝ) :
    (∏ i, pinCoeffs A d q i) = pathMass A.μ d * q := by
  rw [Fin.prod_univ_castSucc]
  simp [pinCoeffs,close,Fin.castSucc_ne_last,pathMass]

theorem massFormula (d : Edge n → S) :
    massTerm (src A) (incoming A) d =
      pathMass A.μ d * A.ν (d (close n)) + pathMass A.ν d * A.μ (d (close n)) := by
  have e := Equiv.prod_comp (prev n) (fun i => dst A i (d i))
  unfold massTerm incoming
  rw [e,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (fun i => dst A i (d i))]
  simp [pathMass,src,dst,close,Fin.castSucc_ne_last]

def weight (s : ℝ) (d : Edge n → S) := s * pathMass A.μ d
variable (P : S →+ V) (D : Spectral.Family V Ω)

def cost (s : ℝ) (d : Edge n → S) :=
  s * (massTerm (src A) (incoming A) d - D.series (n+1) (packet P d))

theorem weightLinear (s : ℝ) (i : Edge n) (hi : i ≠ close n) : LinearAt (weight A s) i := by
  have h := prodLinear (fun j x => if j = close n then 1 else A.μ x) i
    (by intro x y; simp [hi])
  have eq (d : Edge n → S) :
      (∏ j, if j = close n then 1 else A.μ (d j)) = pathMass A.μ d := by
    simpa [pinCoeffs] using pinProd A d 1
  intro d x y
  have u := h d x y
  simp only [eq] at u
  simp only [weight,u,mul_add]

theorem costLinear (s : ℝ) (i : Edge n) : LinearAt (cost A P D s) i := by
  have eq (d : Edge n → S) : massTerm (src A) (incoming A) d =
      (∏ j, src A j (d j)) + ∏ j, dst A j (d j) :=
    congrArg (_ + ·) (Equiv.prod_comp (prev n) (fun j => dst A j (d j)))
  have l := prodLinear (fun j x => src A j x) i (map_add _)
  have r := prodLinear (fun j x => dst A j x) i (map_add _)
  intro d x y
  have up (u : S) : packet P (Function.update d i u) =
      Function.update (packet P d) i (P u) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [packet]
    simp [packet,hj]
  simp only [cost,eq,up,map_add,MultilinearMap.map_update_add]
  have a := l d x y
  have b := r d x y
  dsimp only at a b
  rw [a,b]
  ring

theorem massConv (m : S →+ ℝ)
    (hm : ∀ {s t}, A.cut s → A.cut t → m (A.conv s t) = m s * m t)
    (e : ℕ → S) (k : ℕ) (h : ∀ j ≤ k, A.cut (e j)) :
    A.cut (pathConv A e k) ∧ m (pathConv A e k) = ∏ i : Fin (k+1), m (e i) := by
  induction k with
  | zero => exact ⟨h 0 le_rfl,by simp [pathConv]⟩
  | succ k ih =>
    obtain ⟨hc,he⟩ := ih fun j hj => h j (by omega)
    have ht := h (k+1) le_rfl
    rw [pathConv, Fin.prod_univ_castSucc, hm hc ht, he]
    exact ⟨A.closed hc ht,rfl⟩

theorem pathIdent (m : S →+ ℝ)
    (hm : ∀ {s t}, A.cut s → A.cut t → m (A.conv s t) = m s * m t)
    (d : Edge n → S) (h : ∀ j ≤ n+1, A.cut (atEdge d j)) :
    m (pathConv A (atEdge d) (n+1)) = pathMass m d := by
  simpa only [atPath,pathMass] using (massConv A m hm _ _ h).2
end ATG.Cycle.Fine
