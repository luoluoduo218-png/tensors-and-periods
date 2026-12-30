import Conv.Agreement

/-! Pointwise associativity of signed convolution, including the
absolute integrability needed to change the order of integration. -/
set_option autoImplicit false
noncomputable section

open Real Filter Finset MeasureTheory
open ATG.Cycle.Fine.Analytic
namespace RingPaper

def lineMap : Line →ₗ[ℝ] Line →ₗ[ℝ] Line :=
  LinearMap.mk₂ ℝ line
    (by
      intro f g k
      apply Subtype.ext
      funext x
      change (∫ y, (f.val y + g.val y) * k.val (x-y)) =
        (∫ y, f.val y * k.val (x-y)) + (∫ y, g.val y * k.val (x-y))
      simp_rw [add_mul]
      exact integral_add (line_integrable f k x) (line_integrable g k x))
    (by
      intro c f k
      apply Subtype.ext
      exact smul_convolution (L := mult) (f := f.val) (g := k.val) (y := c))
    (by
      intro f g k
      apply Subtype.ext
      funext x
      change (∫ y, f.val y * (g.val (x-y) + k.val (x-y))) =
        (∫ y, f.val y * g.val (x-y)) + (∫ y, f.val y * k.val (x-y))
      simp_rw [mul_add]
      exact integral_add (line_integrable f g x) (line_integrable f k x))
    (by
      intro c f k
      apply Subtype.ext
      exact convolution_smul (L := mult) (f := f.val) (g := k.val) (y := c))

theorem balance_exists (f g : Line) (x : ℝ) :
    ConvolutionExistsAt (balance f.val) (balance g.val) x mult volume := by
  have h := integrable_step f g 0 x
  rw [iteratedDeriv_zero] at h
  exact h

theorem triple_integrable (f g k : Line) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => balance f.val p.2 *
      (balance g.val (p.1-p.2) * balance k.val (t-p.1))) (volume.prod volume) := by
  obtain ⟨B,hB⟩ := balanced_bound k 0
  rw [iteratedDeriv_zero] at hB
  have c (u : Line) := (balanced (show Rapid u.val from u.property).1).continuous
  have i := ((balanced_int f).convolution_integrand mult (balanced_int g)).norm.mul_const B
  refine i.mono' (((c f).comp continuous_snd).mul
    (((c g).comp (continuous_fst.sub continuous_snd)).mul
      ((c k).comp (continuous_const.sub continuous_fst)))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [← mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem line_assoc (f g k : Line) :
    lineMap (lineMap f g) k = lineMap f (lineMap g k) := by
  apply Subtype.ext
  funext t
  apply mul_left_cancel₀ (exp_pos (t/2)).ne'
  change balance (line (line f g) k).val t = balance (line f (line g k)).val t
  change balance (lineConv (line f g).val k.val) t =
    balance (lineConv f.val (line g k).val) t
  rw [balanced_convolution,balanced_convolution]
  change lineConv (balance (lineConv f.val g.val)) (balance k.val) t =
      lineConv (balance f.val) (balance (lineConv g.val k.val)) t
  rw [balanced_convolution,balanced_convolution]
  exact MeasureTheory.convolution_assoc' mult mult mult mult mul_assoc
    (Eventually.of_forall (balance_exists f g)) (Eventually.of_forall (balance_exists g k))
    (triple_integrable f g k t)

variable {G : Type} [Group G] [Fintype G]

theorem conv_line (a b : Signed G) (g : G) :
    conv a b g = (Fintype.card G:ℝ)⁻¹ • ∑ j, lineMap (a j) (b (j⁻¹*g)) := rfl

theorem conv_assoc (a b c : Signed G) : conv (conv a b) c = conv a (conv b c) := by
  funext g
  simp only [conv_line,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
    ← Finset.smul_sum,line_assoc]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  let T (k : G) := lineMap (a j) (lineMap (b k) (c (k⁻¹ * (j⁻¹*g))))
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft j⁻¹) T)
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = T (j⁻¹*k)
  simp only [T,_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

def convMap : Signed G →ₗ[ℝ] Signed G →ₗ[ℝ] Signed G :=
  LinearMap.mk₂ ℝ conv
    (by
      intro a b c
      funext g
      simp only [conv_line,Pi.add_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib,smul_add])
    (by
      intro r a b
      funext g
      simp only [conv_line,Pi.smul_apply,map_smul,LinearMap.smul_apply,← Finset.smul_sum]
      exact smul_comm _ _ _)
    (by
      intro a b c
      funext g
      simp only [conv_line,Pi.add_apply,map_add,Finset.sum_add_distrib,smul_add])
    (by
      intro r a b
      funext g
      simp only [conv_line,Pi.smul_apply,map_smul,← Finset.smul_sum]
      exact smul_comm _ _ _)

theorem conv_add_left (a b c : Signed G) : conv (a+b) c = conv a c + conv b c :=
  map_add (convMap.flip c) a b

theorem conv_add_right (a b c : Signed G) : conv a (b+c) = conv a b + conv a c :=
  map_add (convMap a) b c

theorem conv_smul_left (r : ℝ) (a b : Signed G) : conv (r • a) b = r • conv a b :=
  map_smul (convMap.flip b) r a

theorem conv_smul_right (r : ℝ) (a b : Signed G) : conv a (r • b) = r • conv a b :=
  map_smul (convMap a) r b

end RingPaper
