import Axis.Cells

/-! The two parts of a pole are integrated separately. No totalized
sum or integral is used before proving summability or integrability. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs MeasureTheory
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

omit [Fintype G] in
theorem regular (P : Pole L) :
    (Function.support (fun v => P.val (.inl v))).Finite ∧
      ∀ g : G, Integrable (fun t : ℝ => P.val (.inr (t,g))) := by
  classical
  rcases P with ⟨_,hp⟩
  unfold poles at hp
  induction hp using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c,rfl⟩ := h
    cases c with
    | place v =>
      refine ⟨(Set.finite_singleton v).subset ?_,fun _ => integrable_zero _ _ _⟩
      intro w hw
      by_contra ne
      exact hw (by simp [indicator,show w ≠ v from ne])
    | time a b lt g =>
      constructor
      · simp [indicator,Function.support]
      intro k
      by_cases eq : k = g
      · simp only [indicator,Sum.elim_inr,if_pos eq]
        exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const.mpr
          (Or.inr measure_Ico_lt_top))
      · simp [indicator,eq]
  | zero => simp [Function.support]
  | add x y _ _ u v =>
    exact ⟨(u.1.union v.1).subset (Function.support_add _ _),fun g => (u.2 g).add (v.2 g)⟩
  | smul a x _ u =>
    refine ⟨u.1.subset ?_,fun g => (u.2 g).const_mul a⟩
    intro v h e
    exact h (show a * x (.inl v) = 0 from mul_eq_zero_of_right a e)

variable (P Q : Pole L)

omit [Fintype G] in
theorem summable_pin :
    Summable (fun v => placeWeight L v * P.val (.inl v)) := by
  classical
  exact (hasSum_sum_of_ne_finset_zero (s:=(regular P).1.toFinset)
    (f:=fun v => placeWeight L v * P.val (.inl v)) fun v h =>
      mul_eq_zero_of_right _ (by simpa [Function.support] using h)).summable

def mass (P : Pole L) :=
  (∑' v : L.All, placeWeight L v * P.val (.inl v)) +
  (∑ g : G, ∫ t : ℝ, P.val (.inr (t,g))) / (Fintype.card G : ℝ)

@[simp] theorem mass_zero : mass (0 : Pole L) = 0 := by simp [mass]

theorem mass_add : mass (P+Q) = mass P + mass Q := by
  have e (g : G) := integral_add ((regular P).2 g) ((regular Q).2 g)
  simp only [mass,Submodule.coe_add,Pi.add_apply,mul_add,
    Summable.tsum_add (summable_pin P) (summable_pin Q),e,sum_add_distrib,add_div]
  ring

theorem mass_neg : mass (-P) = -mass P := by
  have h := mass_add P (-P)
  rw [add_neg_cancel,mass_zero] at h
  linarith

theorem mass_sub : mass (P-Q) = mass P - mass Q := by
  rw [sub_eq_add_neg,mass_add,mass_neg,sub_eq_add_neg]

theorem mass_smul (r : ℝ) : mass (r • P) = r * mass P := by
  simp only [mass,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
    mul_left_comm (placeWeight _ _) r,tsum_mul_left,integral_const_mul,← mul_sum]
  ring

theorem mass_place (v : L.All) : mass (atom (.place v)) = placeWeight L v := by
  classical
  rw [mass,tsum_eq_single v]
  · simp [atom,indicator]
  · intro w h
    simp [atom,indicator,h]

theorem mass_time (a b : ℝ) (lt : a < b) (g : G) :
    mass (atom (L:=L) (.time a b lt g)) = (b-a)/(Fintype.card G:ℝ) := by
  classical
  rw [mass,sum_eq_single g]
  · simp [atom,indicator,integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr lt.le)]
  · intro w _ h
    simp [atom,indicator,h]
  · simp

end RimEuler.Cells
