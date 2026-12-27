import ATG.Slack

/-! Three distinguished outputs on a cycle. The other vertices carry
one-dimensional outputs, hence arbitrary transfer matrices. A scalar
accounts for any part attached through dimension-one bonds. -/
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace ATG.Triangle
variable {R : Type} [CommRing R]

def Subdivided (n : ℕ) (t : R) (l m p : ℕ) : Prop :=
  ∃ (A B C : Matrix (Pair n) (Pair n) R)
    (U V W : List (Matrix (Word n) (Word n) R)) (s : R),
    U.length = l ∧ V.length = m ∧ W.length = p ∧
    ∀ x y z, (∑ i, ∑ k,
      (s * ∑ a, C z (a,k) * W.prod a i) *
        ∑ j, (∑ b, A x (i,b) * U.prod b j) * (∑ c, B y (j,c) * V.prod c k)) =
          target t x y z

theorem contractPaths {n l m p : ℕ} {t : R} (h : Subdivided n t l m p) :
    Possible n t (2^n) := by
  obtain ⟨A,B,C,U,V,W,s,_,_,_,h⟩ := h
  refine ⟨Word n,inferInstance,size n,
    of (fun x r => ∑ b, A x (r.1,b) * U.prod b r.2),
    of (fun y r => ∑ c, B y (r.1,c) * V.prod c r.2),
    of (fun z r => s * ∑ a, C z (a,r.2) * W.prod a r.1),?_⟩
  intro x y
  funext z
  simpa only [mulVec,dotProduct,Fintype.sum_prod_type,pairMap,of_apply] using h x y z

theorem identityPaths {n : ℕ} {t : R} (l m p : ℕ) (h : Possible n t (2^n)) :
    Subdivided n t l m p := by
  classical
  obtain ⟨Q,inst,card,A,B,C,h⟩ := h
  let e : Word n ≃ Q := Fintype.equivOfCardEq ((size n).trans card.symm)
  refine ⟨of (fun x r => A x (r.1, e r.2)), of (fun y r => B y (e r.1,r.2)), C,
    List.replicate l 1, List.replicate m 1, List.replicate p 1,1,
    List.length_replicate,List.length_replicate,List.length_replicate,?_⟩
  intro x y z
  rw [← h x y]
  simp [List.prod_replicate,one_apply,mul_ite,mulVec,dotProduct,
    Fintype.sum_prod_type,pairMap]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  exact congrArg (C z (i,k) * ·) (Equiv.sum_comp e (fun j => A x (i,j) * B y (j,k)))

theorem allLengths (l m p : ℕ) :
    Subdivided 1 (2:ℚ) l m p ∧ ¬ Subdivided 1 (2:ℤ) l m p :=
  ⟨identityPaths l m p obstruction.1, fun h => obstruction.2 (contractPaths h)⟩

end ATG.Triangle
