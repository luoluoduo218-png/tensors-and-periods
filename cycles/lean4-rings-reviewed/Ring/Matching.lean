import Axis.Match
/-! §§7.3, 8. The paper numbers from one. Thus B consists of positions
with odd zero-based index, and never meets itself across the closing edge. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler
namespace RingPaper
variable {n : ℕ}

def rimPoly (w E : Edge n → ℝ) :=
  model (prev n) w 0 0 (fun i _ => E i) (fun _ => false)

def bSide (n : ℕ) : Finset (Edge n) := univ.filter (fun i => i.val % 2 = 1)
def aSide (n : ℕ) : Finset (Edge n) := (bSide n)ᶜ

theorem memB (i : Edge n) : i ∈ bSide n ↔ i.val % 2 = 1 := by
  simp [bSide]

theorem memA (i : Edge n) : i ∈ aSide n ↔ i.val % 2 = 0 := by
  simp only [aSide,mem_compl,memB]
  omega

theorem bCard (n : ℕ) : (bSide n).card = (n+3)/2 := by
  refine card_eq_of_bijective (fun i (hi : i < (n+3)/2) => ⟨2*i+1,by omega⟩) ?_ ?_ ?_
  · intro a h
    rw [memB] at h
    exact ⟨a.val/2,by omega,Fin.ext (by simp only; omega)⟩
  · intro i hi
    rw [memB]
    simp only
    omega
  · intro i j _ _ e
    have q := Fin.mk.inj e
    omega

theorem aCard (n : ℕ) : (aSide n).card = (n+3) - (n+3)/2 := by
  rw [aSide,card_compl,bCard,Fintype.card_fin]

theorem separates (i : Edge n) (h : i ∈ bSide n) : after n i ∉ bSide n := by
  rw [memB] at h
  simp only [memB,next_value]
  split <;> omega

def Perfect (M : Finset (Edge n)) := ∀ i, after n i ∈ M ↔ i ∉ M

theorem bPerfect (h : (n+3)%2 = 0) : Perfect (bSide n) := by
  intro i
  simp only [memB,next_value]
  have : (close n).val = n+2 := rfl
  split
  · rename_i hi; rw [hi,this]; omega
  · omega

theorem aPerfect (h : (n+3)%2 = 0) : Perfect (aSide n) := by
  intro i
  rw [aSide,mem_compl,mem_compl,bPerfect h i]

theorem step (i : Fin (n+2)) : after n i.castSucc = i.succ := by
  have h : i.castSucc ≠ close n := Fin.castSucc_ne_last i
  exact Fin.ext ((next_value _).trans (if_neg h))

theorem alternate {M : Finset (Edge n)} (h : Perfect M) (i : Edge n) :
    i ∈ M ↔ (if i.val%2 = 0 then (0 : Edge n) ∈ M else (0 : Edge n) ∉ M) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [← step i,h,ih,step i,Fin.val_succ,Fin.coe_castSucc]
    by_cases t : i.val%2 = 0
    · rw [if_pos t,if_neg (by omega)]
    · rw [if_neg t,if_pos (by omega),not_not]

theorem perfect_iff {M : Finset (Edge n)} :
    Perfect M ↔ (n+3)%2 = 0 ∧ (M = aSide n ∨ M = bSide n) := by
  constructor
  · intro h
    constructor
    · have c := h (close n)
      have v : after n (close n) = 0 := Fin.ext (by simp [next_value])
      by_contra hn
      have t := alternate h (close n)
      rw [if_pos (by change (n+2)%2 = 0; omega)] at t
      rw [v,t] at c
      exact iff_not_self c
    · by_cases z : (0 : Edge n) ∈ M
      · left
        ext i
        rw [alternate h,memA]
        simp [z]
      · right
        ext i
        rw [alternate h,memB]
        simp [z]
  · rintro ⟨h,rfl|rfl⟩
    · exact aPerfect h
    · exact bPerfect h

theorem covers_iff {M : Finset (Edge n)} :
    Perfect M ↔ M ∈ matchings (prev n) ∧ vertices M = univ := by
  simp only [matchings,mem_filter,mem_univ,true_and,eq_univ_iff_forall,used]
  constructor
  · intro h
    constructor
    · intro i hi
      exact ((show i ∈ M ↔ prev n i ∉ M by simpa [after,prev] using h (prev n i))).mp hi
    · intro i
      by_cases hi : i ∈ M
      · exact .inl hi
      · exact .inr (Classical.byContradiction fun t => hi (by simpa [after,prev] using (h (prev n i)).mpr t))
  · rintro ⟨a,b⟩ i
    have y := a (after n i)
    have z := b (after n i)
    rw [show prev n (after n i) = i from (after n).symm_apply_apply _] at y z
    exact ⟨y,fun u => z.resolve_right u⟩

end RingPaper
