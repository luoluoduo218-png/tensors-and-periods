import Trace.Flip
import Mathlib.Data.List.Rotate

/-! Rerooting the oriented walk: separate the involution converting the
stored closing edge, the order in which vertices are visited, and the
opposite multiplication order induced by the inverse representation. -/
set_option autoImplicit false
noncomputable section
open Finset Matrix ATG.Spectral ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace RingPaper
variable {G Ω : Type} [Group G] {m n : ℕ}

def oriented (x : Edge n → Signed G) (i : Edge n) : Signed G :=
  if i = close n then flip (x i) else x i

theorem oriented_twice (x : Edge n → Signed G) :
    oriented (oriented x) = x := by
  funext i
  by_cases p : i = close n <;> simp [oriented,p,flip_flip]

/-- New vertex i is old vertex i+k. -/
def reroot (x : Edge n → Signed G) (k : Edge n) :=
  oriented (fun i => oriented x (i+k))

/-- At root zero, the first new edge traverses the old closing edge. -/
def backwards (x : Edge n → Signed G) :=
  oriented (fun i : Edge n => flip (oriented x i.rev))

theorem reroot_zero (x : Edge n → Signed G) : reroot x 0 = x := by
  simp only [reroot,add_zero,oriented_twice]

theorem reroot_add (x : Edge n → Signed G) (k l : Edge n) :
    reroot (reroot x k) l = reroot x (k+l) := by
  simp only [reroot,oriented_twice,add_assoc,add_comm l k]

theorem backwards_twice (x : Edge n → Signed G) :
    backwards (backwards x) = x := by
  simp only [backwards,oriented_twice,Fin.rev_rev,flip_flip]

theorem word_reverse {α : Type} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h k
  simp only [List.getElem_reverse,List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.val_rev]
  omega

theorem word_rotate {α : Type} (f : Edge n → α) (k : Edge n) :
    (List.ofFn f).rotate k.val = List.ofFn (fun i => f (i+k)) := by
  apply List.ext_getElem (by simp)
  intro i h l
  simp only [List.getElem_rotate,List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.val_add]

theorem rotated_trace {v w : List (Mat m)} (r : List.IsRotated v w) :
    w.prod.trace = v.prod.trace := by
  rcases r with ⟨k,rfl⟩
  rw [List.rotate_eq_drop_append_take_mod,List.prod_append,Matrix.trace_mul_comm,
    ← List.prod_append,List.take_append_drop]

theorem adjoint_product (v : List (Mat m)) :
    (v.reverse.map Matrix.conjTranspose).prod = v.prodᴴ := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,ih,List.prod_cons,conjTranspose_mul]
    simp

variable [Fintype G] (D : Spectrum G Ω)

def axisWord (x : Edge n → Signed G) (z : Ω) : List (Mat (D.dim z)) :=
  (List.ofFn (oriented x)).reverse.map fun a => D.fourier a z

theorem word_eq (x : Edge n → Signed G) (z : Ω) :
    complexTerm D x z = (axisWord D x z).prod.trace := by
  rw [complexTerm,axisWord,word_reverse,List.map_ofFn]
  congr 3
  funext i
  simp only [Function.comp_apply,oriented,Fin.rev_eq_iff,close,Fin.rev_last]
  split <;> simp only [fourier_flip]

theorem word_reroot (x : Edge n → Signed G) (k : Edge n) (z : Ω) :
    List.IsRotated (axisWord D x z) (axisWord D (reroot x k) z) := by
  apply List.IsRotated.map
  apply List.IsRotated.reverse
  exact ⟨k.val,by rw [word_rotate,reroot,oriented_twice]⟩

theorem word_backwards (x : Edge n → Signed G) (z : Ω) :
    axisWord D (backwards x) z = (axisWord D x z).reverse.map Matrix.conjTranspose := by
  rw [axisWord,axisWord,backwards,oriented_twice,word_reverse]
  simp only [Fin.rev_rev,List.map_reverse,List.reverse_reverse,List.map_ofFn,
    Function.comp_def,fourier_flip]

theorem term_reroot (x : Edge n → Signed G) (k : Edge n) (z : Ω) :
    complexTerm D (reroot x k) z = complexTerm D x z := by
  rw [word_eq,word_eq]
  exact rotated_trace (word_reroot D x k z)

theorem term_backwards (x : Edge n → Signed G) (z : Ω) :
    complexTerm D (backwards x) z = star (complexTerm D x z) := by
  rw [word_eq,word_eq,word_backwards,adjoint_product,trace_conjTranspose]

theorem complex_reroot (x : Edge n → Signed G) (k : Edge n) :
    complexTrace D (reroot x k) = complexTrace D x :=
  tsum_congr (term_reroot D x k)

theorem complex_backwards (x : Edge n → Signed G) :
    complexTrace D (backwards x) = star (complexTrace D x) := by
  rw [complexTrace,complexTrace,tsum_star]
  exact tsum_congr (term_backwards D x)

theorem trace_reroot (x : Edge n → Signed G) (k : Edge n) :
    traceSum D (reroot x k) = traceSum D x :=
  tsum_congr (fun z => congrArg Complex.re (term_reroot D x k z))

theorem trace_backwards (x : Edge n → Signed G) :
    traceSum D (backwards x) = traceSum D x :=
  tsum_congr (fun z => (congrArg Complex.re (term_backwards D x z)).trans (Complex.conj_re _))

theorem energy_oriented (x : Edge n → Signed G) (i : Edge n) :
    quadratic D (oriented x i) = quadratic D (x i) := by
  rw [oriented]
  split <;> simp only [energy_flip]

theorem energy_reroot (x : Edge n → Signed G) (k i : Edge n) :
    quadratic D (reroot x k i) = quadratic D (x (i+k)) := by
  rw [reroot,energy_oriented,energy_oriented]

theorem energy_backwards (x : Edge n → Signed G) (i : Edge n) :
    quadratic D (backwards x i) = quadratic D (x i.rev) := by
  rw [backwards,energy_oriented,energy_flip,energy_oriented]

end RingPaper
