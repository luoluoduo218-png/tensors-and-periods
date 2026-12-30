import Axis.Long

/-! The two endpoint terms are kept until their vanishing is proved.
For a non-monic map on H⁰ the first one cannot be dropped. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset ATG.Cycle.Fine SlotBridge
namespace RimEuler

def alt (d : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range d, (-1 : ℝ)^j * f j

theorem telescope (d : ℕ) (x y z k : ℕ → ℝ)
    (eq : ∀ j, z j = y j - x j + k j + k (j+1)) :
    alt d z = alt d y - alt d x + k 0 - (-1:ℝ)^d * k d := by
  unfold alt
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (-1:ℝ)^j * y j),
      sum_range_succ (fun j => (-1:ℝ)^j * x j),eq d,ih,pow_succ]
    ring

variable {C : Type} [Category.{0} C] [Abelian C]
    {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
    {X Y : CochainComplex D ℤ} (l : Length C) (d : ℕ)

def euler (a : FiniteH F X) := alt d (fun j => l.val (a j).small)

variable [F.Full] [F.Faithful]

theorem unique (a b : FiniteH F X) : euler l d a = euler l d b := by
  unfold euler alt
  apply sum_congr rfl
  intro j _
  exact congrArg (_ * ·) (l.iso (F.preimageIso ((a j).iso ≪≫ (b j).iso.symm)))

variable [F.PreservesZeroMorphisms]
    (f : X ⟶ Y) (a : FiniteH F X) (b : FiniteH F Y)
    (c : FiniteH F (mappingCone f))

theorem boundary :
    euler l d c = euler l d b - euler l d a + loss l f a b 0 -
      (-1:ℝ)^d * loss l f a b d :=
  telescope d _ _ _ (fun j => loss l f a b j) fun j => by
    simp only [Nat.cast_add,Nat.cast_one]
    exact component l f a b c j

theorem cone_difference (bottom : Mono ((H D 0).map f))
    (top : IsZero ((H D d).obj X)) :
    euler l d c = euler l d b - euler l d a := by
  rw [boundary,loss_zero l f a b 0 bottom,loss_zero l f a b d (top.mono _)]
  ring

end RimEuler
