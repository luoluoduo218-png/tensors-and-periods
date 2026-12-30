import ATG.Decay
import ATG.Smooth

/-! Time convolution at each colour and uniform averaging on G. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff
namespace ATG.Cycle.Fine.Analytic
abbrev mult := ContinuousLinearMap.mul ℝ ℝ
def lineConv (f g : ℝ → ℝ) := MeasureTheory.convolution f g mult volume

theorem lineConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    lineConv f g x = ∫ y, f y * g (x-y) := rfl

theorem line_twist (s : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    twisted s (lineConv f g) x = lineConv (twisted s f) (twisted s g) x := by
  unfold twisted
  rw [lineConv_apply,lineConv_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have e : exp (s*x) = exp (s*y) * exp (s*(x-y)) := by rw [← exp_add]; congr 1; ring
  rw [e]
  ring

theorem compact_sum {J : Type} (U : Finset J) (f : J → ℝ → ℝ)
    (hf : ∀ j, HasCompactSupport (f j)) : HasCompactSupport (fun x => ∑ j ∈ U, f j x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i U hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

variable {G : Type} {a b : Signed G}

def Cut (a : Signed G) := ∀ g, HasCompactSupport (a g).val ∧ ∀ x, 0 ≤ (a g).val x

theorem Cut.add (ha : Cut a) (hb : Cut b) : Cut (a+b) :=
  fun g => ⟨(ha g).1.add (hb g).1,fun x => add_nonneg ((ha g).2 x) ((hb g).2 x)⟩

theorem smooth (a : Signed G) (g : G) : ContDiff ℝ ∞ (a g).val :=
  (show Rapid (a g).val from (a g).property).1

theorem line_smooth (a : Signed G) (hb : Cut b) (g j : G) :
    ContDiff ℝ ∞ (lineConv (a g).val (b j).val) :=
  (hb j).1.contDiff_convolution_right mult (smooth a g).continuous.locallyIntegrable (smooth b j)

theorem line_positive (ha : Cut a) (hb : Cut b) (g j : G) (x : ℝ) :
    0 ≤ lineConv (a g).val (b j).val x :=
  integral_nonneg (fun y => mul_nonneg ((ha g).2 y) ((hb j).2 _))

variable [Group G] [Fintype G]

def product (a b : Signed G) (g : G) (x : ℝ) :=
  (Fintype.card G:ℝ)⁻¹ * ∑ j, lineConv (a j).val (b (j⁻¹*g)).val x

theorem product_smooth (a : Signed G) (hb : Cut b) (g : G) :
    ContDiff ℝ ∞ (product a b g) :=
  contDiff_const.mul (ContDiff.sum fun _ _ => line_smooth a hb _ _)

theorem product_compact (ha : Cut a) (hb : Cut b) (g : G) :
    HasCompactSupport (product a b g) := by
  apply HasCompactSupport.mul_left (f := fun _ => (Fintype.card G:ℝ)⁻¹)
  exact compact_sum _ _ fun j => (ha j).1.convolution mult (hb _).1

def convolve (a b : Signed G) : Signed G := by
  classical
  exact if h : Cut a ∧ Cut b then fun g =>
    ⟨product a b g,rapidCompact (product_smooth a h.2 g) (product_compact h.1 h.2 g)⟩
    else 0

theorem conv_eq (ha : Cut a) (hb : Cut b) (g : G) :
    (convolve a b g).val = product a b g := by
  simp [convolve,ha,hb]

theorem product_cut (ha : Cut a) (hb : Cut b) : Cut (convolve a b) := by
  intro g
  rw [conv_eq ha hb]
  exact ⟨product_compact ha hb g, fun _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => line_positive ha hb _ _ _)⟩

theorem product_support (ha : Cut a) (hb : Cut b) {z : ℝ} {u : G}
    (p : 0 < (convolve a b u).val z) :
    ∃ x y g j, x+y = z ∧ g*j = u ∧ 0 < (a g).val x ∧ 0 < (b j).val y := by
  rw [conv_eq ha hb,product] at p
  have ex : ∃ j, 0 < lineConv (a j).val (b (j⁻¹*u)).val z := by
    by_contra! h
    exact (not_le.mpr p) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun j _ => h j))
  obtain ⟨g,e⟩ := ex
  have ex' : ∃ x, 0 < (a g).val x * (b (g⁻¹*u)).val (z-x) := by
    by_contra! h
    exact (not_le.mpr e) (integral_nonpos h)
  obtain ⟨x,h⟩ := ex'
  exact ⟨x,z-x,g,g⁻¹*u,by ring,mul_inv_cancel_left _ _,
    pos_of_mul_pos_left h ((hb _).2 _),pos_of_mul_pos_right h ((ha _).2 _)⟩

theorem line_moment (f g : Line) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, twisted s (lineConv f.val g.val) x) = moment s hs f * moment s hs g := by
  simp_rw [line_twist]
  exact integral_convolution mult (Line.integral f hs) (Line.integral g hs)

theorem product_moment (ha : Cut a) (hb : Cut b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : G) :
    moment s hs (convolve a b g) =
    (Fintype.card G:ℝ)⁻¹ * ∑ j, moment s hs (a j) * moment s hs (b (j⁻¹*g)) := by
  let f (j : G) := lineConv (a j).val (b (j⁻¹*g)).val
  have hi (j : G) (_ : j ∈ univ) : Integrable (twisted s (f j)) := by
    exact Line.integral ⟨f j,rapidCompact (line_smooth a hb _ _)
      ((ha j).1.convolution mult (hb _).1)⟩ hs
  change (∫ x, twisted s (convolve a b g).val x) = _
  rw [conv_eq ha hb]
  have e (x : ℝ) : twisted s (product a b g) x =
      (Fintype.card G:ℝ)⁻¹ * ∑ j, twisted s (f j) x := by
    simp only [product,twisted,f]
    rw [mul_left_comm,Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul,integral_finset_sum _ hi]
  simp_rw [f,line_moment _ _ hs]

theorem average_product (ha : Cut a) (hb : Cut b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    average G s hs (convolve a b) = average G s hs a * average G s hs b := by
  have reindex (j : G) : ∑ g, moment s hs (b (j⁻¹*g)) = ∑ g, moment s hs (b g) :=
    Equiv.sum_comp (Equiv.mulLeft j⁻¹) (fun g => moment s hs (b g))
  simp only [average,AddMonoidHom.coe_mk,ZeroHom.coe_mk,product_moment ha hb,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,reindex,← Finset.sum_mul]
  ring

def seam (G : Type) [Group G] [Fintype G] : Seam (Signed G) G where
  val a x g := (a g).val x
  cut := Cut
  μ := average G 0 ⟨le_rfl,zero_le_one⟩
  ν := average G 1 ⟨zero_le_one,le_rfl⟩
  conv := convolve
  mass := by
    intro a h
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun x => mul_nonneg (exp_pos _).le ((h j).2 x))
  mulμ h k := average_product h k _
  mulν h k := average_product h k _
  closed := product_cut
  support h k p := product_support h k p

theorem functions_spec (G : Type) [Group G] [Fintype G] : Functions (seam G) where
  ext h := funext fun g => Subtype.ext (funext fun x => h x g)
  add _ _ _ _ := rfl
  smooth a _ g := smooth a g
  nn _ h x g := (h g).2 x
  includeFn := by
    classical
    intro f g l r sm nn box
    have hf : HasCompactSupport f := HasCompactSupport.intro (isCompact_Icc (a:=l) (b:=r))
      fun x hx => (nn x).eq_or_lt.elim Eq.symm (fun h => (hx (box x h)).elim)
    let w : Line := ⟨f,rapidCompact sm hf⟩
    let a : Signed G := fun j => if j = g then w else 0
    refine ⟨a,?_,?_,?_⟩
    · intro j
      by_cases h : j = g
      · rw [show a j = w by simp [a,h]]
        exact ⟨hf,nn⟩
      · rw [show a j = 0 by simp [a,h]]
        exact ⟨HasCompactSupport.zero,fun _ => le_rfl⟩
    · intro x
      change (a g).val x = f x
      simp [a,w]
    · intro x j h
      change (a j).val x = 0
      simp [a,h]

end ATG.Cycle.Fine.Analytic
