import ATG.Density
import Mathlib.MeasureTheory.Integral.Prod

/-! The transform of a product measure uses π(g)⁻¹, hence the order of
the two matrices is reversed. This is proved entry by entry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

def wave (s : ℂ) (π : G →* Spectral.Mat m) (p : ℝ × G) : Spectral.Mat m :=
  Complex.exp (s*p.1) • π p.2⁻¹

theorem reverseWave (s : ℂ) (π : G →* Spectral.Mat m) (x y : ℝ × G) :
    wave s π (x.1+y.1,x.2*y.2) = wave s π y * wave s π x := by
  simp only [wave,_root_.mul_inv_rev,map_mul,Complex.ofReal_add,mul_add,Complex.exp_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]

variable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {A : Seam S G} {a b : S}

theorem wave_meas (s : ℂ) (π : G →* Spectral.Mat m) (i j : Fin m) :
    Measurable fun p : ℝ × G => wave s π p i j := by
  have h : Measurable (fun g : G => π g⁻¹ i j) := measurable_of_countable _
  have f : Measurable (fun t : ℝ => Complex.exp (s*t)) :=
    (continuous_const.mul Complex.continuous_ofReal).cexp.measurable
  exact (f.comp measurable_fst).mul (h.comp measurable_snd)

theorem wave_int (F : Functions A) (mass : Mass A) (ha : A.cut a)
    (s : ℂ) (π : G →* Spectral.Mat m) (i j : Fin m) :
    Integrable (fun p : activeSet A a => wave s π p.val i j) (weightedMeasure A a) := by
  obtain ⟨l,r,win⟩ := mass.compact a ha
  have h (g : G) : ∃ k : ℝ, ∀ t ∈ Set.Icc l r, ‖wave s π (t,g) i j‖ ≤ k := by
    have reg : Continuous fun x : ℝ => wave s π (x,g) i j :=
      (continuous_const.mul Complex.continuous_ofReal).cexp.mul (continuous_const (y := π g⁻¹ i j))
    obtain ⟨k,hk⟩ := ((isCompact_Icc (a := l) (b := r)).image reg.norm).bddAbove
    exact ⟨k,fun x hx => hk ⟨x,hx,rfl⟩⟩
  choose k hk using h
  obtain ⟨B,_,up⟩ := widen k
  haveI : IsFiniteMeasure (weightedMeasure A a) := (density A F mass a ha).finite
  apply (integrable_const B).mono' ((wave_meas s π i j).comp measurable_subtype_coe).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p =>
    (hk p.val.2 p.val.1 (win _ _ p.property)).trans (up _)

def joinPoint (p : activeSet A a × activeSet A b) : ℝ × G :=
  (p.1.val.1+p.2.val.1,p.1.val.2*p.2.val.2)

theorem join_meas : Measurable (joinPoint (A := A) (a := a) (b := b)) := by
  have mul : Measurable (fun p : G × G => p.1 * p.2) := measurable_of_countable _
  have m₁ : Measurable (fun z : activeSet A a × activeSet A b => z.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have m₂ : Measurable (fun z : activeSet A a × activeSet A b => z.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  exact (m₁.fst.add m₂.fst).prodMk (mul.comp (m₁.snd.prodMk m₂.snd))

/-- Multiplication pushes the product of the weighted measures to the
convolution. This is independent of the spectral family. -/
def HaarProduct (A : Seam S G) : Prop := ∀ {a b : S}, A.cut a → A.cut b →
  (weightedMeasure A (A.conv a b)).map (fun p => p.val) =
    ((weightedMeasure A a).prod (weightedMeasure A b)).map joinPoint

structure PacketIntegral (A : Seam S G) (P : S →+ V) (D : Spectral.Family V Ω) where
  exponent : Ω → ℂ
  rep : ∀ z, G →* Spectral.Mat (D.dim z)
  entry : ∀ r, A.cut r → ∀ z i j, D.A z (P r) i j =
    ∫ p : activeSet A r, wave (exponent z) (rep z) p.val i j ∂weightedMeasure A r

theorem reverseIntegral (F : Functions A) (mass : Mass A) (mul : HaarProduct A)
    (ca : A.cut a) (cb : A.cut b) (s : ℂ) (π : G →* Spectral.Mat m) (i j : Fin m) :
    (∫ p : activeSet A (A.conv a b), wave s π p.val i j ∂weightedMeasure A (A.conv a b)) =
    ∑ k, (∫ y : activeSet A b, wave s π y.val i k ∂weightedMeasure A b) *
      (∫ x : activeSet A a, wave s π x.val k j ∂weightedMeasure A a) := by
  haveI : IsFiniteMeasure (weightedMeasure A a) := (density A F mass a ca).finite
  haveI : IsFiniteMeasure (weightedMeasure A b) := (density A F mass b cb).finite
  let f (k) (x : activeSet A a) := wave s π x.val k j
  let g (k) (y : activeSet A b) := wave s π y.val i k
  have eq (u : activeSet A a × activeSet A b) :
      wave s π (joinPoint u) i j = ∑ k, f k u.1 * g k u.2 := by
    rw [joinPoint,reverseWave,Matrix.mul_apply]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have h (k) (_ : k ∈ univ) : Integrable (fun u => f k u.1 * g k u.2)
      ((weightedMeasure A a).prod (weightedMeasure A b)) :=
    (wave_int F mass ca s π k j).mul_prod (wave_int F mass cb s π i k)
  rw [← integral_map (φ := fun p : activeSet A (A.conv a b) => p.val)
      measurable_subtype_coe.aemeasurable (wave_meas s π i j).aestronglyMeasurable,
    mul ca cb,integral_map join_meas.aemeasurable (wave_meas s π i j).aestronglyMeasurable]
  simp_rw [eq]
  rw [integral_finset_sum _ h]
  apply sum_congr rfl
  intro k _
  rw [integral_prod_mul (f k) (g k)]
  exact mul_comm _ _

theorem PacketIntegral.reverse {P : S →+ V} {D : Spectral.Family V Ω}
    (K : PacketIntegral A P D) (F : Functions A) (mass : Mass A) (mul : HaarProduct A) :
    AntiFourier A P D := by
  intro r t hr ht z
  ext i j : 1
  rw [K.entry _ (A.closed hr ht),Matrix.mul_apply]
  simp_rw [K.entry _ ht,K.entry _ hr]
  exact reverseIntegral F mass mul hr ht _ _ _ _

end ATG.Cycle.Fine
