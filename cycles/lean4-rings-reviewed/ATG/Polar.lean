import ATG.Quantities

/-! Reduce the many-factor expression to exactly the two-edge polarization
of Volume I, including normalization and the order of a noncommutative word. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ATG.Cycle.Fine
variable {S G V Ω : Type} [AddCommGroup S] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem traceSq {m} (M : Spectral.Mat m) :
    (Mᴴ * M).trace.re = Spectral.hs M ^ 2 := by
  rw [Spectral.square,sum_comm]
  simp only [Matrix.trace,diag_apply,mul_apply,conjTranspose_apply,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm,← Complex.normSq_eq_norm_sq]
  exact congrArg Complex.re (Complex.mul_conj _)

theorem polarTerm {m} (X Y : Spectral.Mat m) :
    (Yᴴ * X).trace.re =
      (Spectral.hs (X+Y)^2 - Spectral.hs X^2 - Spectral.hs Y^2)/2 := by
  have cross : (Xᴴ * Y).trace.re = (Yᴴ * X).trace.re := by
    have e : Xᴴ * Y = (Yᴴ * X)ᴴ := by simp
    rw [e,trace_conjTranspose]
    rfl
  simp only [← traceSq,conjTranspose_add,add_mul,mul_add,trace_add,Complex.add_re,cross]
  ring

variable (A : Seam S G) (P : S →+ V) (D : Spectral.Family V Ω)

def AntiFourier : Prop := ∀ {r t : S}, A.cut r → A.cut t → ∀ z,
    D.A z (P (A.conv r t)) = D.A z (P t) * D.A z (P r)

theorem ordered (af : AntiFourier A P D) (e : ℕ → S) (k : ℕ)
    (h : ∀ j ≤ k, A.cut (e j)) (z : Ω) :
    D.A z (P (pathConv A e k)) =
      (List.ofFn (fun i : Fin (k+1) => D.A z (P (e i.rev.val)))).prod := by
  induction k with
  | zero => simp [pathConv,List.ofFn_succ]
  | succ k ih =>
    have h' (j) (hj : j ≤ k) := h j (by omega)
    have hc := (massConv A A.μ A.mulμ e k h').1
    rw [pathConv,af hc (h _ le_rfl), ih h',List.ofFn_succ,List.prod_cons]
    simp

def convolution (d : Edge n → S) := pathConv A (atEdge d) (n+1)

theorem traceWord (af : AntiFourier A P D) (d : Edge n → S)
    (h : ∀ j ≤ n+1, A.cut (atEdge d j)) (z : Ω) :
    Spectral.term (n+1) (D.A z) (packet P d) =
      ((D.A z (P (d (close n))))ᴴ * D.A z (P (convolution A d))).trace.re := by
  rw [Spectral.term_apply, List.ofFn_succ, List.prod_cons, convolution, ordered A P D af _ _ h]
  simp only [Fin.rev_zero, Fin.rev_succ, Fin.succ_ne_zero,if_false,if_true,packet,close,atPath]

theorem polarization (af : AntiFourier A P D) (d : Edge n → S)
    (h : ∀ j ≤ n+1, A.cut (atEdge d j)) :
    D.series (n+1) (packet P d) =
      energy D (P (convolution A d + d (close n))) - energy D (P (convolution A d)) -
      energy D (P (d (close n))) := by
  have sq (v : V) : Summable fun z => Spectral.hs (D.A z v) ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) (D.energy v)
  let x := P (convolution A d)
  let y := P (d (close n))
  rw [map_add]
  change (∑' z, Spectral.term (n+1) (D.A z) (packet P d)) =
    energy D (x+y) - energy D x - energy D y
  have eq (z : Ω) : Spectral.term (n+1) (D.A z) (packet P d) =
      (Spectral.hs (D.A z (x+y))^2 - Spectral.hs (D.A z x)^2 - Spectral.hs (D.A z y)^2)/2 := by
    rw [traceWord A P D af _ h,map_add]
    exact polarTerm _ _
  simp_rw [eq]
  rw [tsum_div_const, ((sq (x+y)).sub (sq x)).tsum_sub (sq y), (sq (x+y)).tsum_sub (sq x)]
  unfold energy
  ring

/-- The right side is the polarized explicit formula applied at zero. -/
def polarized (r c : S) := A.μ r * A.ν c + A.ν r * A.μ c -
    (energy D (P (r+c)) - energy D (P r) - energy D (P c))

theorem costConv (af : AntiFourier A P D) (scale : ℝ) (d : Edge n → S)
    (h : ∀ j ≤ n+1, A.cut (atEdge d j)) :
    cost A P D scale d = scale * polarized A P D (convolution A d) (d (close n)) := by
  rw [cost, massFormula, polarization A P D af d h, polarized]
  unfold convolution
  rw [pathIdent A A.μ A.mulμ d h, pathIdent A A.ν A.mulν d h]

end ATG.Cycle.Fine
