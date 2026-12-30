import ATG.Twists

set_option autoImplicit false
noncomputable section
open Finset
namespace ATG.Cycle.Fine
variable {J S G I : Type} [AddCommGroup S] [Group G] {n : ℕ}

theorem mem_subtract [DecidableEq J] (e : ℕ → J) (k : ℕ) (u : Fin k → Bool)
    (j : J) (T : Finset J) :
    j ∈ subtractCuts e k u T ↔ (∃ i : Fin k, j = e i.val ∧ u i = false) ∨ j ∈ T := by
  induction k generalizing T with
  | zero => simp [subtractCuts]
  | succ k ih =>
    rw [subtractCuts,ih,Fin.exists_fin_succ'] 
    cases h : u (Fin.last k) <;> simp [h,or_assoc,or_comm,or_left_comm]

def below (n : ℕ) (pin top : Bool) : Finset (Tag n) :=
  if top then ∅ else {lastTag n pin}

def rimCuts (pin top : Bool) (u : Fin (n+2) → Bool) :=
  subtractCuts (edgeTag n) (n+2) u (below n pin top)

theorem mem_aux (pin top : Bool) (u : Fin (n+2) → Bool) (j : Fin (n+1)) :
    guardTag n (j.val+1) ∉ rimCuts pin top u := by
  rw [aux_tag,rimCuts,mem_subtract]
  cases pin <;> cases top <;> simp [edgeTag,below,lastTag]

theorem mem_pin (pin top : Bool) (u : Fin (n+2) → Bool) :
    lastTag n true ∈ rimCuts pin top u ↔ pin = true ∧ top = false := by
  rw [rimCuts,mem_subtract]
  cases pin <;> cases top <;> simp [edgeTag,below,lastTag]

theorem mem_close (pin top : Bool) (u : Fin (n+2) → Bool) :
    Sum.inl (close n) ∈ rimCuts pin top u ↔ pin = false ∧ top = false := by
  rw [rimCuts,mem_subtract]
  have ne (i : Fin (n+2)) : Sum.inl (close n) ≠ edgeTag n i.val := by
    rw [path_tag]; simp [close,Ne.symm (Fin.castSucc_ne_last i)]
  cases pin <;> cases top <;> simp [ne,below,lastTag]

theorem mem_edge (pin top : Bool) (u : Fin (n+2) → Bool) (i : Fin (n+2)) :
    Sum.inl i.castSucc ∈ rimCuts pin top u ↔ u i = false := by
  rw [rimCuts,mem_subtract]
  have e (j : Fin (n+2)) : (Sum.inl i.castSucc = edgeTag n j.val) ↔ i = j := by
    rw [path_tag]
    simp
  cases pin <;> cases top <;> simp [e,below,lastTag,close,Fin.castSucc_ne_last]

variable (u P : I → ℝ) (b : Edge n → ℝ) (x d : Edge n → S) (h : ℕ → S)

theorem rim_chord (pin top : Bool) (z : Fin (n+2) → Bool) :
    (twist u P b x d h (rimCuts pin top z)).chord = 0 := by
  funext j
  have ne := mem_aux pin top z j.castSucc
  change guardTag n (j.val+1) ∉ _ at ne
  simp [twist,ne]

theorem rim_close (top : Bool) (z : Fin (n+2) → Bool) :
    (twist u P b x d h (rimCuts false top z)).rim =
      vertex x d (Fin.snoc (α := fun _ => Bool) z top) := by
  have ne := mem_aux false top z (Fin.last n)
  change guardTag n (n+1) ∉ _ at ne
  funext i
  induction i using Fin.lastCases with
  | last => cases top <;> simp [twist,vertex,mem_close,ne,close]
  | cast i => cases hi : z i <;> simp [twist,vertex,mem_edge,hi,ne]

theorem rim_pin (top : Bool) (z : Fin (n+2) → Bool) :
    (twist u P b x d h (rimCuts true top z)).rim =
      corner x d (Fin.snoc (α := fun _ => Bool) z top) := by
  have ne := mem_aux true top z (Fin.last n)
  change guardTag n (n+1) ∉ _ at ne
  funext i
  induction i using Fin.lastCases with
  | last => simp [twist,corner,fixed,path,vertex,mem_close,ne,close]
  | cast i => cases hi : z i <;> simp [twist,corner,fixed,path,vertex,mem_edge,hi,ne,close,
      Fin.castSucc_ne_last]

variable [Fintype I] (β : I → ℝ)
def unaryMass (X : Twist n S I) (i : Edge n) := ∑ v, β v * X.unary i v

theorem unary_eq (unit : (∑ v, β v * u v) = 1) (U : Finset (Tag n)) (i : Edge n) :
    unaryMass β (twist u P b x d h U) i =
      b i - if i = close n ∧ lastTag n true ∈ U then ∑ v, β v * P v else 0 := by
  have e : (∑ v, β v * (b i * u v)) = b i := by
    calc
      _ = b i * ∑ v, β v * u v := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = b i := by rw [unit,mul_one]
  unfold unaryMass
  by_cases hi : i = close n ∧ lastTag n true ∈ U
  · simp only [twist,if_pos hi,mul_sub,sum_sub_distrib,e]
  · simp only [twist,if_neg hi,sub_zero,e]

theorem width_close (unit : (∑ v, β v * u v) = 1) (top : Bool)
    (z : Fin (n+2) → Bool) :
    unaryMass β (twist u P b x d h (rimCuts false top z)) = b := by
  funext i
  simp [unary_eq u P b x d h β unit,mem_pin]

theorem width_pin (A : Seam S G) (unit : (∑ v, β v * u v) = 1) (top : Bool)
    (z : Fin (n+2) → Bool) :
    widths (unaryMass β (twist u P b x d h (rimCuts true top z))) (src A) (incoming A)
        (corner x d (Fin.snoc (α := fun _ => Bool) z top)) =
      pinWidth A b x d (∑ v, β v * P v) (Fin.snoc (α := fun _ => Bool) z top) := by
  funext i
  by_cases e : i = close n
  · subst i
    cases top <;> simp [pinWidth,pinBase,widths,unary_eq u P b x d h β unit,mem_pin,close]
    ring
  simp [pinWidth,pinBase,widths,unary_eq u P b x d h β unit,e]

end ATG.Cycle.Fine
