import Axis.Operations
import Axis.Centered

/-! Vol. I L9461–9464 without any restriction on the original graph.
The entire pole on the inactive axis and every incident thickness
are unchanged. Width one is obtained by changing only active poles. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs


variable (X : Div n L M) (b : Outside n G) (p : Pin n L M)

def keep (i : Edge n) (e : Label n) := if i ∈ key e then parts X b e else 0

def extraStar (i : Edge n) : Outside n G := fun e => keep X b i (.inr e)

def starBase (i : Edge n) : Div n L M :=
  realize L M (fun j => 1 - fee (extraStar X b i) j)
    (fun e => keep X b i (.inl (.inl e))) (fun j => keep X b i (.inl (.inr j)))

def spokes (i : Edge n) : Div n L M :=
  { starBase X b i with unary := fun j => if j = i then X.unary j else (starBase X b i).unary j }

theorem star_parts (i : Edge n) (e : Label n) :
    parts (spokes X b i) (extraStar X b i) e = keep X b i e := by
  rcases e with (e|j)|e <;> rfl

theorem keep_all :
    same (some p) X b (spokes X b p.axis) (extraStar X b p.axis) := by
  constructor
  · simp [active,spokes]
  · intro e h
    have t : p.axis ∈ key e := by
      by_contra a
      exact h fun j hj => mem_erase.mpr ⟨fun r => a (r ▸ hj),mem_univ _⟩
    rw [star_parts,keep,if_pos t]

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω) (i : Edge n)

theorem centered : ∀ e ∈ gamma D (spokes X b i) (extraStar X b i), i ∈ e := by
  classical
  intro e he
  obtain ⟨s,t,rfl⟩ := mem_image.mp he
  by_contra a
  have r := (mem_filter.mp t).2
  rw [Paper.transform_eq,star_parts,keep,if_neg a,map_zero] at r
  exact r rfl

theorem star_unit (h : ∑ v, L.archWeight v = 1) {j : Edge n} (d : j ≠ i) :
    adjusted (spokes X b i) (extraStar X b i) j = 1 := by
  have r : width (spokes X b i) j = width (starBase X b i) j := by
    simp [width,widthAt,unaryMass,spokes,d]
  rw [widths_eq,full,r,starBase,realizes h]
  ring

theorem star_one (h : ∑ v, L.archWeight v = 1) :
    matching D (spokes X b i) (extraStar X b i) (univ.erase i) = 1 := by
  rw [matching,Graph.no_edges (Graph.erase_center (centered X b D i))]
  exact prod_eq_one fun _ t => star_unit X b i h (mem_erase.mp t).1

end AllPairs
end RimEuler
