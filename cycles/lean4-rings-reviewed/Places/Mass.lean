import Places.Pole

/-! Fibre counts for finite quotients, and preservation of total mass.
Vol. I L1082–1086 gives the hypothesis on the place weights alone. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle.Fine RimEuler.Cells RimEuler.AllPairs
open scoped Classical
namespace RingPaper.PlaceLift

variable {G H J : Type} [Group G] [Group H] [Group J]
    {L : Level G} {L' : Level H} {L'' : Level J}
    [Fintype H] (π : H →* G) (hπ : Function.Surjective π)

include hπ in
theorem same_card (g k : G) :
    (univ.filter (fun h => π h = g)).card = (univ.filter (fun h => π h = k)).card := by
  obtain ⟨h,e⟩ := hπ (k * g⁻¹)
  apply Finset.card_equiv (Equiv.mulLeft h)
  intro i
  simp only [mem_filter,mem_univ,true_and]
  change π i = g ↔ π (h * i) = k
  rw [map_mul,e,mul_assoc,mul_eq_left,inv_mul_eq_one,eq_comm]

variable [Fintype G]

include hπ in
theorem count (g : G) :
    (univ.filter (fun h => π h = g)).card * Fintype.card G = Fintype.card H := by
  have e := sum_fiberwise univ π (fun _ => 1 : H → ℕ)
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at e
  rw [mul_comm,← e]
  exact (sum_const_nat (s:=univ) (fun k _ => same_card π hπ k g)).symm

theorem mass_sum {ι : Type} (s : Finset ι) (P : ι → Pole L) :
    mass (∑ i ∈ s, P i) = ∑ i ∈ s, mass (P i) := by
  let m : Pole L →+ ℝ := ⟨⟨mass,mass_zero⟩,mass_add⟩
  exact map_sum m P s

include hπ in
theorem mass_timeAtoms (a b : ℝ) (lt : a < b) (g : G) :
    mass (timeAtoms (L':=L') π a b lt g) = (b-a)/(Fintype.card G:ℝ) := by
  simp only [timeAtoms,mass_sum,mass_time,sum_const,nsmul_eq_mul]
  have c : ((univ.filter (fun h => π h = g)).card : ℝ) * Fintype.card G = Fintype.card H :=
    by exact_mod_cast count π hπ g
  have hH : (Fintype.card H:ℝ) ≠ 0 := by positivity
  have hG : (Fintype.card G:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (b-a) * c

variable (f : L'.All → L.All) (hf : ∀ v, (f ⁻¹' {v}).Finite)
  (hw : ∀ v, ∑ w ∈ (hf v).toFinset, placeWeight L' w = placeWeight L v)

include hw in
theorem mass_up (P : Pole L) : mass (up π hπ f hf P) = mass P := by
  rcases P with ⟨p,hp⟩
  unfold poles at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c,rfl⟩ := h
    change mass (up π hπ f hf (atom c)) = mass (atom c)
    cases c with
    | place v =>
      rw [up_place,placeAtoms,mass_sum,mass_place]
      simp_rw [mass_place]
      exact hw v
    | time a b lt g =>
      rw [up_time,mass_time,mass_timeAtoms π hπ]
  | zero =>
    change mass (up π hπ f hf 0) = mass (0 : Pole L)
    simp
  | add x y hx hy i j =>
    change mass (up π hπ f hf (⟨x,hx⟩ + ⟨y,hy⟩)) = mass ((⟨x,hx⟩ : Pole L) + ⟨y,hy⟩)
    rw [map_add,mass_add,mass_add,i,j]
  | smul a x hx i =>
    change mass (up π hπ f hf (a • (⟨x,hx⟩ : Pole L))) = mass (a • (⟨x,hx⟩ : Pole L))
    rw [map_smul,mass_smul,mass_smul,i]

end RingPaper.PlaceLift
