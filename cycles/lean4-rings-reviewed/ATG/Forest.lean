import ATG.Quotient

/-! Wide path forests are built by successive monic cones. Compute both
Euler differences from individual corner lengths. No Euler identity for
a closed cycle is taken as an input. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine

def face {k : ℕ} (f : (Fin (k+1) → Bool) → ℝ) (b : Bool) (v : Fin k → Bool) : ℝ :=
  f (Fin.snoc (α := fun _ => Bool) v b)

theorem faces {k : ℕ} (f : (Fin (k+1) → Bool) → ℝ) :
    mixed f = mixed (face f true) - mixed (face f false) := by
  have prod (u : Fin k → Bool) (b : Bool) :
      parity (Fin.snoc (α := fun _ => Bool) u b) = parity u * sign b := by
    unfold parity
    rw [Fin.prod_univ_castSucc]
    simp
  unfold mixed
  rw [← Equiv.sum_comp (Fin.snocEquiv (n := k) (fun _ => Bool)) (fun x => parity x * f x),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  change parity (Fin.snoc (α := fun _ => Bool) v true) * face f true v +
    parity (Fin.snoc (α := fun _ => Bool) v false) * face f false v = _
  rw [prod,prod]
  simp [sign,sub_eq_add_neg]

variable {C : Type} [Category.{0} C] [Abelian C]

/-- Recursively collecting the path-forest zero-degree objects at wide
corners. The arrow across a forest step is monic by the forest bound.
Each base case is only a *single corner* of the original twist. -/
inductive Forest (l : Length C) : {k : ℕ} → ((Fin k → Bool) → ℝ) → C → Prop where
  | singleton (f : (Fin 0 → Bool) → ℝ) (X : C)
      (base : l.val X = f (fun _ => true)) : Forest l f X
  | step {k : ℕ} (f : (Fin (k+1) → Bool) → ℝ) {X Y Z : C} (i : X ⟶ Y) (mono : Mono i)
      (out : cokernel i ≅ Z)
      (bottom : Forest l (face f false) X) (top : Forest l (face f true) Y) :
      Forest l f Z

theorem Forest.euler {l : Length C} {k : ℕ} {f : (Fin k → Bool) → ℝ} {X : C}
    (a : Forest l f X) : l.val X = mixed f := by
  induction a with
  | singleton f X h =>
    rw [h,mixed,Fintype.sum_unique]
    simp [parity]
    exact congrArg f (Subsingleton.elim _ _)
  | step f i m e _ _ lo up =>
    rw [← l.iso e,l.quotient,up,lo,faces f]

variable {S G V : Type} [AddCommGroup S] [Group G] [NormedAddCommGroup V]
    {n : ℕ} (A : Seam S G) {P : S →+ V} (H : Arithmetic (Edge n) P)

/-- Removing the mark and removing the closing seam at the top leave
different *bottom* twists. Their upper path faces agree everywhere. -/
theorem commonFace (b : Edge n → ℝ) (x d : Edge n → S) (q : ℝ) :
    face (pinCube A H b x d q) true =
      face (fun u => actual A H b (vertex x d u)) true := by
  funext v
  let u := Fin.snoc (α := fun _ => Bool) v true
  have last : u (close n) = true := Fin.snoc_last _ _
  have e : corner x d u = vertex x d u := by
    funext i
    by_cases hi : i = close n
    · subst i; simp [corner,vertex,fixed,path,last]
    simp [corner,vertex,fixed,path,hi]
  have s : pinWidth A b x d q u = widths b (src A) (incoming A) (vertex x d u) := by
    funext i
    unfold pinWidth
    rw [e]
    by_cases hi : i = close n
    · subst i; simp [widths,pinBase,last]; ring
    simp [widths,pinBase,hi]
  change H.chi (pinWidth A b x d q u) (corner x d u) = _
  rw [s,e]
  rfl
end ATG.Cycle.Fine
