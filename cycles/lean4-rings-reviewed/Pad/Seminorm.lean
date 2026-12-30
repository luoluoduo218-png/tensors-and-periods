import Pad.Norm

/-! The exact maximum of the individual suprema in both manuscripts. -/
set_option autoImplicit false
noncomputable section
open Real Finset
namespace Quantitative

variable {G : Type} {a : ℝ} {f : Test G}

def rows (a : ℝ) (f : Test G) (j : ℕ) : Set ℝ :=
  {y | ∃ g x, sample a f j g x = y}

def paperSize (a : ℝ) (k : ℕ) (f : Test G) :=
  (univ : Finset (Fin (k+1))).sup' univ_nonempty (fun n => sSup (rows a f n.val))

theorem Decay.rows_bounded (h : Decay a f) (n : ℕ) : BddAbove (rows a f n) :=
  BddAbove.mono (t:=values a n f) (fun {_} hx => ⟨n,le_refl n,hx⟩) (h.finite n)

theorem finite_iff (a : ℝ) (f : Test G) :
    (∀ k, BddAbove (values a k f)) ↔ ∀ n, BddAbove (rows a f n) := by
  refine ⟨fun h n => BddAbove.mono (t:=values a n f) (fun {_} hx => ⟨n,le_refl n,hx⟩) (h n),?_⟩
  intro h k
  choose M bound using fun n => bddAbove_def.mp (h n)
  let m := fun n : Fin (k+1) => M n.val
  refine ⟨univ.sup' univ_nonempty m,?_⟩
  rintro _ ⟨n,hn,q⟩
  exact le_sup'_of_le m (mem_univ (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (k+1))) (bound n _ q)

variable [Nonempty G]

theorem Decay.size_eq (h : Decay a f) (k : ℕ) : size a k f = paperSize a k f := by
  unfold size paperSize
  apply le_antisymm
  · apply csSup_le (populated ..)
    rintro _ ⟨n,hn,q⟩
    exact le_sup'_of_le (fun j : Fin (k+1) => sSup (rows a f j.val))
      (mem_univ (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (k+1))) (le_csSup (h.rows_bounded n) q)
  · apply sup'_le
    intro n _
    obtain ⟨g⟩ := ‹Nonempty G›
    apply csSup_le (s:=rows a f n.val) ⟨sample a f n.val g 0,g,0,rfl⟩
    intro y hy
    exact le_csSup (h.finite k) ⟨n.val,Nat.lt_succ_iff.mp n.isLt,hy⟩

end Quantitative
