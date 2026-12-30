import Axis.Incidence

/-! The original diagram indexes seams by an ordered pair i<j. We
send each label, including every auxiliary chord, to that pair. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle ATG.Cycle.Fine
namespace RimEuler

variable {n : ℕ}

open SlotBridge

def first (s : Side n) : Edge n :=
  ⟨s.ends.1,lt_trans s.oriented.1 s.oriented.2⟩

def second (s : Side n) : Edge n :=
  ⟨s.ends.2,s.oriented.2⟩

theorem sorted (s : Side n) : first s < second s := s.oriented.1

def pair (s : Side n) : Finset (Edge n) := {first s,second s}

theorem pair_size (s : Side n) : (pair s).card = 2 :=
  card_pair (sorted s).ne

theorem rim_order (e : Edge n) :
    (first (.inl e),second (.inl e)) =
      if e = close n then (after n e,e) else (e,after n e) := by
  have a := oriented e
  dsimp only at a
  split <;> rename_i h
  · rw [if_pos h] at a
    exact Prod.ext (Fin.ext (congrArg Prod.fst a)) (Fin.ext (congrArg Prod.snd a))
  · rw [if_neg h] at a
    exact Prod.ext (Fin.ext (congrArg Prod.fst a)) (Fin.ext (congrArg Prod.snd a))

theorem rim_pair (e : Edge n) : pair (.inl e) = ends e := by
  have a := rim_order e
  unfold pair ends
  split at a <;> obtain ⟨r,s⟩ := Prod.mk.inj a <;> rw [r,s]
  exact pair_comm _ _

theorem sorted_eq {s t : Side n} (h : pair s = pair t) : s.ends = t.ends := by
  have f (u : Side n) (v : Edge n) (a : v ∈ pair u) : first u ≤ v ∧ v ≤ second u := by
    simp only [pair,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl <;> simp [(sorted u).le]
  have a := le_antisymm (f s _ (show first t ∈ pair s from by rw [h];simp [pair])).1
    (f t _ (show first s ∈ pair t from by rw [←h];simp [pair])).1
  have b := le_antisymm (f t _ (show second s ∈ pair t from by rw [←h];simp [pair])).2
    (f s _ (show second t ∈ pair s from by rw [h];simp [pair])).2
  exact Prod.ext (congrArg Fin.val a) (congrArg Fin.val b)

theorem apart_chord (i : Edge n) (j : Fin n) :
    pair (.inl i) ≠ pair (.inr j) := by
  intro h
  have a := sorted_eq h
  simp only [Side.ends] at a
  split at a <;> obtain ⟨p,q⟩ := Prod.mk.inj a <;> omega

theorem pair_injective : Function.Injective (pair (n:=n)) := by
  rintro (e|i) (f|j) h
  · rw [rim_pair,rim_pair] at h
    exact congrArg Sum.inl (edge_inj h)
  · exact (apart_chord e j h).elim
  · exact (apart_chord f i h.symm).elim
  · have a := congrArg Prod.snd (sorted_eq h)
    simp [Side.ends] at a
    exact congrArg Sum.inr (Fin.ext a)


end RimEuler
