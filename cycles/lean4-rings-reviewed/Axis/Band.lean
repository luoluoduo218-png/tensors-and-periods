import Axis.Active

/-! Band independence here is literal equality of the extended
divisors, not a postulated cohomological invariance of widths. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (L : Level G) (M : ℝ)

theorem extend_unit (r : ℝ) (v : L.All) :
    Function.extend (L.place M) (fun u => r * L.unit M u) 0 v =
      Sum.elim (fun _ => r) (fun _ => 0) v := by
  by_cases h : ∃ u, L.place M u = v
  · obtain ⟨u,rfl⟩ := h
    rw [(L.distinct M).extend_apply]
    cases u <;> simp [Level.place,Level.unit]
  rcases v with a|b
  · exact (h ⟨.inl a,rfl⟩).elim
  · simp [Function.extend,h]

theorem band_eq (w : Edge n → ℝ) (x : Edge n → Signed G) (y : Fin n → Signed G) :
    L.atBand M (realize L M w x y) = L.atBand 0 (realize L 0 w x y) := by
  apply Subtype.ext
  refine twist_ext (fun i v => ?_) (fun _ => rfl) (fun _ => rfl)
  simp only [Level.atBand,Level.expand,realize,extend_unit]

theorem zero_chord (w : Edge n → ℝ) (x : Edge n → Signed G) :
    realize L 0 w x 0 = normalForm L w x := by
  refine twist_ext (fun i v => ?_) (fun _ => rfl) (fun _ => rfl)
  simp only [realize,normalForm,incident_zero]

variable {L M} (R : Complexes n (seam G) L) (D : Spectrum G Ω)

theorem to_normal (w : Edge n → ℝ) (x : Edge n → Signed G) :
    atDiv R (realize L M w x 0) = χ R w x := by
  rw [atDiv,band_eq,zero_chord]
  rfl

theorem rectangle_width (h : ∑ v, L.archWeight v = 1) :
    width (rectangle n L M) = fun _ => 1 :=
  realizes h _ _ _

theorem rectangle_value (h : ∑ v, L.archWeight v = 1) :
    value D (rectangle n L M) univ = 1 := by
  have none : support D (rectangle n L M).rim = ∅ := by
    ext e
    simp [live,rectangle,realize]
  rw [value,empty_graph (by rw [none,induced_all]),rectangle_width h]
  simp

theorem rectangle_wide (h : ∑ v, L.archWeight v = 1) :
    Wide D L M (rectangle n L M) := by
  refine ⟨0,0,fun _ => zero_allowance D,fun _ => zero_allowance D,fun i => ?_⟩
  change incident _ _ i ≤ width _ i
  rw [incident_zero,rectangle_width h]
  simp [charges]

theorem rectangle_length (h : ∑ v, L.archWeight v = 1) (inert : Inertia R D) :
    atDiv R (rectangle n L M) = scale R := by
  unfold atDiv rectangle
  rw [band_eq]
  exact R.of_wide _ fun j hj _ =>
    inert 0 (rectangle n L 0) (rectangle_wide D h) j (by omega)


end RimEuler
