import Axis.Rebase

/-! Insert a fixed background of auxiliary chords and compensate
its two end masses by a uniform archimedean pole. The functions
need not vanish. No cohomology invariance under adding a null
seam is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace Background

variable (b : Fin n → Signed G) {D : Spectrum G Ω}

def Null (D : Spectrum G Ω) (b : Fin n → Signed G) := ∀ j, D.fourier (b j) = 0


abbrev put (X : Div n L M) : Div n L M := Rebase.put b (chordCharge b) X

def clearChords (X : Div n L M) : Div n L M where
  unary i v := X.unary i v + chordCharge X.chord i * L.unit M v
  rim := X.rim
  chord := 0

theorem back (X : Div n L M) : put X.chord (clearChords X) = X := by
  refine twist_ext (fun _ _ => by simp [put,Rebase.put,clearChords]) (fun _ => rfl) ?_
  simp [put,Rebase.put,clearChords]

theorem add_charge (c : Fin n → Signed G) (i : Edge n) :
    chordCharge (c+b) i = chordCharge c i + chordCharge b i := by
  unfold chordCharge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Pi.add_apply,map_add]
  split_ifs <;> ring

theorem keep_width (h : ∑ v, L.archWeight v = 1) (X : Div n L M) :
    width (put b X) = width X := by
  funext i
  unfold width widthAt incident
  rw [Rebase.pole_shift b (chordCharge b) h]
  simp only [put,Rebase.put,add_charge]
  ring

theorem keep_packet (hb : Null D b) (X : Div n L M) (j : Fin n) :
    D.fourier ((put b X).chord j) = D.fourier (X.chord j) := by
  simp only [put,Rebase.put,Pi.add_apply,map_add,hb j,add_zero]

theorem transport_wide (hb : Null D b) (h : ∑ v, L.archWeight v = 1)
    {X : Div n L M} (u : Wide D L M X) : Wide D L M (put b X) := by
  obtain ⟨s,t,r,c,le⟩ := u
  refine ⟨s,t,r,fun j => ?_,fun i => ?_⟩
  · have v := c j
    unfold Allowance Switch at v ⊢
    rw [keep_packet b hb]
    exact v
  · change incident s t i ≤ width (put b X) i
    rw [keep_width b h]
    exact le i


end Background
end RimEuler
