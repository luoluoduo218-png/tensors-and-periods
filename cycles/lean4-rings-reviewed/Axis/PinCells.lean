import Axis.CellMass

/-! Extension by zero from any finite place table. A pole here and
a pole from another table live in the same space before taking differences. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

section
variable (L)
omit [Fintype G] in
theorem in_span (p : L.All → ℝ) (h : (Function.support p).Finite) :
    Sum.elim p (0 : ℝ × G → ℝ) ∈ poles L := by
  classical
  have e : Sum.elim p (0 : ℝ × G → ℝ) =
      ∑ v ∈ h.toFinset, p v • indicator (Cell.place (L:=L) v) := by
    funext x
    rw [sum_apply]
    rcases x with v|⟨t,g⟩
    · by_cases z : p v = 0
      · simp [indicator,z]
      · simp [indicator,z,Function.support]
    · simp [indicator]
  rw [e]
  exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (atom (.place v)).property)

variable (m : ℝ) (P : L.At m → ℝ)

theorem extend_finite : (Function.support (Function.extend (L.place m) P 0)).Finite := by
  classical
  refine (Set.finite_range (L.place m)).subset ?_
  intro v h
  by_contra ne
  exact h (by simp [Function.extend,show ¬ ∃ x, L.place m x = v from ne])

def fromTable : Pole L := ⟨_,in_span L _ (extend_finite L m P)⟩

theorem from_effective (hp : ∀ v, 0 ≤ P v) : Effective (fromTable L m P) := by
  rintro (v|t)
  · by_cases hv : ∃ x, L.place m x = v
    · obtain ⟨x,rfl⟩ := hv
      simpa [fromTable,(L.distinct m).extend_apply] using hp x
    simp [fromTable,Function.extend,hv]
  · exact le_rfl

theorem from_mass : mass (fromTable L m P) = Paper.mass L m P := by
  classical
  let X : Div 0 L m := ⟨fun _ => P,0,0⟩
  have a := (extend_mass X 0).tsum_eq
  unfold mass
  rw [show (∑' v, placeWeight L v * (fromTable L m P).val (.inl v)) =
      Paper.mass L m P from a]
  simp [fromTable]

end

variable (X : L.Divisor n (Signed G))

def fromDiv (i : Edge n) : Pole L :=
  ⟨_,in_span L (X.val.unary i) (by
    obtain ⟨m,A,e⟩ := X.property
    rw [← e]
    exact extend_finite _ _ _)⟩

theorem from_band (Y : Div n L M) (i : Edge n) :
    fromDiv (L.atBand M Y) i = fromTable L M (Y.unary i) := rfl

def arch (L : Level G) := fromTable L 0 (L.unit 0)

theorem arch_mass (h : ∑ v, L.archWeight v = 1) : mass (arch L) = 1 :=
  (from_mass _ _ _).trans (L.normalized h 0)

end RimEuler.Cells
