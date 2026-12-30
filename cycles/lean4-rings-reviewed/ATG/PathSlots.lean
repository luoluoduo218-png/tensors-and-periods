import ATG.WideCube

/-! Build forest objects from H⁰ on individual corners. -/
set_option autoImplicit false
noncomputable section
open Finset CategoryTheory CategoryTheory.Limits
namespace ATG.Cycle.Fine
variable {C J : Type} [Category.{0} C] [Abelian C] [DecidableEq J]

def edges (e : ℕ → J) (k : ℕ) := (range k).image e

def subtractCuts (e : ℕ → J) : (k : ℕ) → (Fin k → Bool) → Finset J → Finset J
  | 0, _, T => T
  | k+1, u, T => subtractCuts e k (fun i => u i.castSucc)
    (if u (Fin.last k) then T else insert (e k) T)

theorem snocCuts (e : ℕ → J) (k : ℕ) (u : Fin k → Bool) (b : Bool) (T : Finset J) :
    subtractCuts e (k+1) (Fin.snoc (α := fun _ => Bool) u b) T =
      subtractCuts e k u (if b then T else insert (e k) T) := by
  simp [subtractCuts]

namespace WideCube
variable (R : WideCube J C) (T : Finset J) (e : ℕ → J) (k : ℕ)

theorem path_span : R.span T (edges e (k+1)) =
    pathSpan (fun i => R.image T (e i)) k := by
  rw [span,edges,sup_image]
  rfl

def along (j : J) : Branch (pathSpan (fun i => R.image T (e i)) k) (R.image T j) where
  source := R.slot (insert j T) (edges e (k+1))
  π := (R.branch T (edges e (k+1)) j).π
  f := R.rise T (edges e (k+1)) j ≫ eqToHom
    (congrArg (fun s : Subobject (R.W T) => cokernel s.arrow) (R.path_span T e k))
  natural := by
    have tr : ∀ (a b : Subobject (R.W T)) (h : a = b), cokernel.π a.arrow ≫
        eqToHom (congrArg (fun s : Subobject (R.W T) => cokernel s.arrow) h) = cokernel.π b.arrow :=
      by rintro a _ rfl; simp
    rw [← Category.assoc,show R.rise T (edges e (k+1)) j =
      (R.branch T (edges e (k+1)) j).f from rfl,(R.branch T _ j).natural,Category.assoc,tr _ _ (R.path_span T e k)]

theorem along_monic (j : J) (m : Mono (R.rise T (edges e (k+1)) j)) :
    Mono (R.along T e k j).f := by
  change Mono (R.rise T (edges e (k+1)) j ≫ eqToHom _)
  infer_instance

theorem forest (l : Length C) (f : (Fin k → Bool) → ℝ)
    (regular : ∀ i < k, ∀ U, Mono (R.rise U (edges e i) (e i)))
    (base : ∀ u, l.val (R.W (subtractCuts e k u T)) = f u) :
    Forest l f (R.slot T (edges e k)) := by
  induction k generalizing T with
  | zero =>
    rw [edges,Finset.range_zero,Finset.image_empty]
    exact Forest.singleton _ _ ((l.iso (R.emptyIso T)).trans (base _))
  | succ k ih =>
    have eq : edges e (k+1) = insert (e k) (edges e k) := by
      rw [edges,range_add_one,image_insert]; rfl
    rw [eq]
    refine Forest.step f (R.rise T (edges e k) (e k)) (regular _ (Nat.lt_succ_self k) _)
      (R.nextIso T (edges e k) (e k)) ?_ ?_
    · apply ih _ _ (fun i hi => regular _ (by omega))
      intro u
      simpa only [snocCuts,face,Bool.false_eq_true,if_false]
        using base (Fin.snoc (α := fun _ => Bool) u false)
    · apply ih _ _ (fun i hi => regular _ (by omega))
      intro u
      simpa only [snocCuts,face,if_true] using base (Fin.snoc (α := fun _ => Bool) u true)

end WideCube
end ATG.Cycle.Fine
