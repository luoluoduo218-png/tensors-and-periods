import Places.Tower
import Axis.PinCells

/-! Restriction preserves the same mass-one archimedean pole used
to make the real pencil of §7.2. This is a pointwise identity. -/
set_option autoImplicit false
noncomputable section
open NumberField ATG.Cycle.Fine ATG.Cycle.Fine.Fields RimEuler.Cells
namespace RingPaper.PlaceLift

variable {G : Type} [Group G] [Fintype G] (L : Level G)

theorem arch_at (v : L.Arch) : (arch L).val (.inl (.inl v)) = 1 := by
  change Function.extend (L.place 0) (L.unit 0) 0 (L.place 0 (.inl v)) = 1
  rw [(L.distinct 0).extend_apply]
  rfl

theorem arch_prime {q : ℕ} (v : L.atPrime q) : (arch L).val (.inl (.inr ⟨q,v⟩)) = 0 := by
  change Function.extend (L.place 0) (L.unit 0) 0 (.inr ⟨q,v⟩) = 0
  by_cases h : ∃ i, L.place 0 i = .inr ⟨q,v⟩
  · obtain ⟨i,e⟩ := h
    rw [← e,(L.distinct 0).extend_apply]
    cases i with
    | inl w => cases e
    | inr p => rfl
  · simp [Function.extend,h]

variable (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsTotallyComplex K] [IsTotallyComplex E]

theorem lift_arch : lift K E (arch (level K)) = arch (level E) := by
  apply Subtype.ext
  funext p
  rw [lift,up_apply]
  rcases p with (v|⟨q,v⟩)|t
  · exact (arch_at (level K) _).trans (arch_at (level E) v).symm
  · exact (arch_prime (level K) (below K E v)).trans (arch_prime (level E) v).symm
  · rfl

theorem lift_line (P : Pole (level K)) (a : ℝ) :
    lift K E (P + a • arch (level K)) = lift K E P + a • arch (level E) := by
  rw [map_add,map_smul,lift_arch]

end RingPaper.PlaceLift
