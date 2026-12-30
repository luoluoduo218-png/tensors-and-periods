import Pad.Switch
import Slots.FirstGap

/-! Insert the constructive availability proof into the earlier first gap. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace SlotBridge

variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G}

theorem first_from_volume (H : Quantitative.VolumeI D) (Q : Raw n (seam G) L)
    (wide : Inertia Q.diagram D) (orig : Original Q.diagram (functions_spec G))
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ) (hc : (seam G).cut c)
    (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (ch : Chain (seam G) (atEdge Y.d) Y.h (n+1)) (b : Edge n → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t, r ≤ t →
      let P := board Y (L.unit M) (lifted b t) (functions_spec G)
      let W := P.small Q.diagram
      (P.chain Q.diagram).Upper ∧
      (∀ s, Nonempty (Link.Comparison (P.link Q.diagram) s)) ∧
      (∀ s : List (Tag n), s.Nodup →
        ∃ ok : Permitted (seam G) (s.map P.part),
          Nonempty (Canonical P Q.diagram (functions_spec G) s ok)) ∧
      (∀ i < n+2, ∀ U, Mono (W.rise U (edges (edgeTag n) i) (edgeTag n i))) ∧
      Mono (W.rise ∅ (edges (edgeTag n) (n+2)) (lastTag n true)) ∧
      (∀ i < n+1, W.rise ∅ {guardTag n i,edgeTag n (i+1)} (guardTag n (i+1)) = 0) ∧
      W.rise ∅ {guardTag n (n+1),lastTag n false} (lastTag n true) = 0 ∧
      Propagation.Result P Q.diagram (functions_spec G)
        (all_effective Y (L.unit M) (lifted b t) (functions_spec G)) :=
  first_gap Q (Quantitative.available H) wide orig h c M hc wc Y ch b

end SlotBridge
