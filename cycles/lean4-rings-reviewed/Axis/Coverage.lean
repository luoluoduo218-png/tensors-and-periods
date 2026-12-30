import Axis.Sides

/-! The old chart contains the rim and the fan from 0. The missing
pairs are precisely i<j with i positive and j at least i+2.
They start at (1,3) on a square. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

open SlotBridge
namespace AllPairs

abbrev Extra (n : ℕ) := {p : Edge n × Edge n // 0 < p.1.val ∧ p.1.val + 2 ≤ p.2.val}
abbrev Label (n : ℕ) := Side n ⊕ Extra n

def ordered : Label n → Edge n × Edge n
  | .inl s => (first s,second s)
  | .inr a => a.val

theorem forward (e : Label n) : (ordered e).1 < (ordered e).2 := by
  rcases e with s | a
  · exact sorted s
  · exact show a.val.1.val < a.val.2.val from by have := a.property; omega

theorem chart_form (s : Side n) :
    (first s).val = 0 ∨ (second s).val = (first s).val + 1 := by
  change s.ends.1 = 0 ∨ s.ends.2 = s.ends.1 + 1
  rcases s with e|j
  · simp only [Side.ends]; split <;> simp
  · exact Or.inl rfl

theorem extra_ne (s : Side n) (a : Extra n) : ordered (.inl s) ≠ ordered (.inr a) := by
  intro e
  have t : (ordered (.inl s)).1.val = 0 ∨
      (ordered (.inl s)).2.val = (ordered (.inl s)).1.val + 1 := chart_form s
  rw [e] at t
  simp only [ordered] at t
  have := a.property
  omega

theorem ordered_injective : Function.Injective (ordered (n:=n)) := by
  rintro (s|a) (t|b) h
  · have e := Prod.mk.inj h
    refine congrArg Sum.inl (pair_injective ?_)
    rw [pair,pair,e.1,e.2]
  · exact (extra_ne s b h).elim
  · exact (extra_ne t a h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

theorem covers {i j : Edge n} (h : i < j) : ∃! e : Label n, ordered e = (i,j) := by
  have ij : i.val < j.val := h
  have existence : ∃ e : Label n, ordered e = (i,j) := by
    by_cases near : j.val = i.val + 1
    · have u : i ≠ close n := by
        intro eq; rw [eq,show (close n).val = n+2 from rfl] at near; omega
      refine ⟨.inl (.inl i),?_⟩
      rw [ordered,rim_order,if_neg u]
      exact Prod.ext rfl (Fin.ext ((next_value i).trans ((if_neg u).trans near.symm)))
    by_cases z : i.val = 0
    · by_cases last : j.val = n+2
      · refine ⟨.inl (.inl (close n)),?_⟩
        rw [ordered,rim_order,if_pos rfl]
        exact Prod.ext (Fin.ext ((next_value _).trans ((if_pos rfl).trans z.symm)))
          (Fin.ext last.symm)
      · let k : Fin n := ⟨j.val-2,by omega⟩
        refine ⟨.inl (.inr k),?_⟩
        exact Prod.ext (Fin.ext z.symm)
          (Fin.ext (show k.val + 2 = j.val from by dsimp [k]; omega))
    · exact ⟨.inr ⟨(i,j),by dsimp; omega⟩,rfl⟩
  obtain ⟨e,t⟩ := existence
  exact ⟨e,t,fun _ e' => ordered_injective (e'.trans t.symm)⟩

def key (e : Label n) : Finset (Edge n) := {(ordered e).1,(ordered e).2}

theorem key_injective : Function.Injective (key (n:=n)) := by
  intro a b h
  have inc (e f : Label n) (t : key e = key f) : (ordered f).1 ≤ (ordered e).1 ∧
      (ordered e).2 ≤ (ordered f).2 := by
    have u : (ordered e).1 ∈ key f := by rw [← t]; simp [key]
    have v : (ordered e).2 ∈ key f := by rw [← t]; simp [key]
    simp only [key,mem_insert,mem_singleton] at u v
    constructor
    · rcases u with p|p <;> rw [p]
      exact (forward f).le
    · rcases v with p|p <;> rw [p]
      exact (forward f).le
  exact ordered_injective (Prod.ext (le_antisymm (inc _ _ h.symm).1 (inc _ _ h).1)
    (le_antisymm (inc _ _ h).2 (inc _ _ h.symm).2))

theorem key_chart (s : Side n) : key (.inl s) = pair s := rfl


end AllPairs
end RimEuler
