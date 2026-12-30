import Axis.Complete

/-! Accounting for the uncut extra pairs in the width tests. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

variable (S : System n L) {D : Spectrum G Ω} (b : Outside n G)

def fee (i : Edge n) : ℝ :=
  ∑ e, ((if e.val.1 = i then (seam G).μ (b e) else 0) +
    (if e.val.2 = i then (seam G).ν (b e) else 0))

def full (X : Div n L M) (b : Outside n G) (i : Edge n) := width X i + fee b i

theorem no_fee (i : Edge n) : fee (0 : Outside n G) i = 0 := by simp [fee]

abbrev put (X : Div n L M) := Rebase.put 0 (fee b) X

def restore (X : Div n L M) : Div n L M where
  unary i v := X.unary i v + fee b i * L.unit M v
  rim := X.rim
  chord := X.chord

theorem back (X : Div n L M) : put b (restore b X) = X := by
  refine twist_ext (fun _ _ => by simp [put,Rebase.put,restore]) (fun _ => rfl) ?_
  simp [put,Rebase.put,restore]

theorem put_zero (X : Div n L M) : put 0 X = X := by
  refine twist_ext (fun _ _ => by simp [put,Rebase.put,no_fee]) (fun _ => rfl) ?_
  simp [put,Rebase.put]

theorem read (h : ∑ v, L.archWeight v = 1) (X : Div n L M) :
    full (put b X) b = width X := by
  funext i
  unfold full width widthAt
  rw [Rebase.pole_shift _ _ h]
  simp only [put,Rebase.put,add_zero]
  ring

theorem width_restore (h : ∑ v, L.archWeight v = 1) (X : Div n L M) :
    width (restore b X) = full X b := by
  rw [← read b h (restore b X),back]

abbrev pull := Rebase.pull (0 : Fin n → Signed G) (fee b) (restrict S b)

theorem reference (X : Div n L M) : atDiv (pull S b).diagram X = atAll S (put b X) b :=
  Rebase.at_pull _ _ _ _

/-- The upper half of inertia on all axes with allowances on every
actual pair. -/
def WideRule (D : Spectrum G Ω) : Prop :=
  ∀ {m : ℝ} (X : Div n L m) (c : Outside n G)
    (u : Edge n → Signed G) (v : Fin n → Signed G) (t : Outside n G),
    (∀ i, Allowance D (X.rim i) (u i)) → (∀ j, Allowance D (X.chord j) (v j)) →
    (∀ e, Allowance D (c e) (t e)) →
    (∀ i, incident u v i + fee t i ≤ full X c i) →
    ∀ j : ℤ, 0 < j → IsZero ((H S.Big j).obj (S.R c (L.atBand m X)))

theorem free {y : Signed G} (z : D.fourier y = 0) : Allowance D y 0 := by
  have a := zero_allowance D
  unfold Allowance Switch at *
  simpa only [z,map_zero] using a

theorem inertia (hb : Silent D b) (h : ∑ v, L.archWeight v = 1) (w : WideRule S D) :
    Inertia (pull S b).diagram D := by
  rintro m X ⟨u,v,r,t,k⟩ j hj
  change IsZero ((H S.Big j).obj
    (S.R b (Rebase.send (0 : Fin n → Signed G) (fee b) (L.atBand m X))))
  rw [Rebase.at_band]
  refine w (put b X) b u v 0 r ?_ (fun e => free (hb e)) ?_ j hj
  · simpa only [put,Rebase.put,add_zero] using t
  · intro i
    rw [read b h,no_fee,add_zero]
    exact k i


end AllPairs
end RimEuler
