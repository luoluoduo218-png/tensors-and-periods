import Ring.Framework
import Conv.Shift
import Trace.Absolute
/-! Vol. I L8894–8967 supplies a normalized profile at one trivial
type with two opposite nonzero frequencies. The multiplicity of a zero
is indexed here by Fin (F.mult j t), not by a bare real ordinate. -/
set_option autoImplicit false
noncomputable section
open Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
open RimEuler RimEuler.Cells RimEuler.AllPairs
namespace RingPaper
variable {n : ℕ}

open CategoryTheory Limits NumberField SlotBridge ATG.Cycle.Fine.Fields
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [Fintype J] {U : Models K J} {F : Models.Continuation U}

open ATG.Spectral Matrix
namespace Isolate

def node (F : Models.Continuation U) (j : J) (t : ℝ) : Finset F.Occurrence := by
  classical
  exact univ.image (fun k : Fin (F.mult j t) => ⟨j,t,k⟩)

theorem node_mem (j : J) (t : ℝ) (z : F.Occurrence) :
    z ∈ node F j t ↔ z.1 = j ∧ z.2.1 = t := by
  classical
  rcases z with ⟨i,u,k⟩
  constructor
  · intro h
    obtain ⟨l,_,e⟩ := mem_image.mp h
    exact ⟨(congrArg Sigma.fst e).symm,(congrArg (fun x : F.Occurrence => x.2.1) e).symm⟩
  · rintro ⟨e,d⟩
    change i = j at e
    change u = t at d
    subst i
    subst u
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩

theorem node_card (j : J) (t : ℝ) : (node F j t).card = F.mult j t := by
  classical
  unfold node
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i k e
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2

/-- This is the normalized *packet* from the cardinal profile proof.
The two orders are equal by conjugation. No translated value or Euler
characteristic is supplied; even the energy will be computed below. -/
structure Source (F : Models.Continuation U) (j : J) (ω : ℝ) (p : Signed (Gal K)) : Prop where
  positive : 0 < ω
  trivial : ∀ g, U.rep j g = 1
  dimension : U.dim j = 1
  isZero : F.Λ j (Models.crit ω) = 0
  orders : F.mult j (-ω) = F.mult j ω
  effective : ∀ g t, 0 ≤ (p g).val t
  onPair : ∀ z : F.Occurrence, z.1 = j → (z.2.1 = ω ∨ z.2.1 = -ω) → F.spectrum.fourier p z = 1
  quiet : ∀ z : F.Occurrence, ¬(z.1 = j ∧ (z.2.1 = ω ∨ z.2.1 = -ω)) → F.spectrum.fourier p z = 0

variable {j : J} {ω : ℝ} {p : Signed (Gal K)}
  (h : Source F j ω p)

include h
theorem mult_pos : 0 < F.mult j ω := (F.zero_iff _ _).mpr h.isZero

theorem evaluate (f : F.Occurrence → ℝ) (r : ℝ)
    (good : ∀ z, z.1 = j → (z.2.1 = ω ∨ z.2.1 = -ω) → f z = r)
    (bad : ∀ z, ¬(z.1 = j ∧ (z.2.1 = ω ∨ z.2.1 = -ω)) → f z = 0) :
    HasSum f (2 * (F.mult j ω:ℝ) * r) := by
  classical
  let s := node F j ω ∪ node F j (-ω)
  have mem (z : F.Occurrence) : z ∈ s ↔ z.1 = j ∧ (z.2.1 = ω ∨ z.2.1 = -ω) := by
    rw [show s = node F j ω ∪ node F j (-ω) from rfl,mem_union,node_mem,node_mem,and_or_left]
  have sep : Disjoint (node F j ω) (node F j (-ω)) := by
    apply disjoint_left.mpr
    intro z l y
    have eq : ω = -ω := ((node_mem _ _ _).mp l).2.symm.trans ((node_mem _ _ _).mp y).2
    linarith [h.positive]
  have fin : HasSum f (∑ z ∈ s, f z) :=
    hasSum_sum_of_ne_finset_zero fun z a => bad z (mt (mem z).mpr a)
  convert fin using 1
  rw [sum_congr (s₁:=s) (s₂:=s) (g:=fun _ => r) rfl
    (fun z e => good _ ((mem z).mp e).1 ((mem z).mp e).2), sum_const,
    show s.card = F.mult j ω + F.mult j ω by
      rw [show s = node F j ω ∪ node F j (-ω) from rfl,card_union_of_disjoint sep,
        node_card,node_card,h.orders],nsmul_eq_mul]
  push_cast
  ring

theorem at_dimension (z : F.Occurrence) (r : z.1 = j) : F.spectrum.dim z = 1 := by
  change U.dim z.1 = 1
  rw [r,h.dimension]

theorem energy : quadratic F.spectrum p = F.mult j ω := by
  have t := evaluate h (fun z => hs (F.spectrum.fourier p z)^2) 1
  have a : HasSum (fun z => hs (F.spectrum.fourier p z)^2) (2*(F.mult j ω : ℝ)*1) := by
    apply t
    · intro z r y
      rw [h.onPair z r y,← traceSq,conjTranspose_one,one_mul,trace_one,Fintype.card_fin,
        at_dimension h z r]
      simp
    · intro z r
      rw [h.quiet z r,← traceSq,mul_zero,trace_zero,Complex.zero_re]
  rw [quadratic,a.tsum_eq]
  ring

end Isolate
end RingPaper
