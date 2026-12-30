import ATG.Level
import ATG.Geometry
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! A single divisor diagram of cochain complexes. Every finite band is
extended by zero to the same place set. Its sections are genuine H⁰ and
its Euler value is computed from cohomology, not supplied as a function. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
namespace ATG.Cycle.Fine
variable {G S : Type} [Group G] [Fintype G] [AddCommGroup S] {n : ℕ}

namespace Level
variable (L : Level G)

abbrev All := L.Arch ⊕ (Σ q : ℕ, L.atPrime q)
abbrev At (M : ℝ) := (L.places M).P

def place (M : ℝ) : L.At M → L.All :=
  Sum.map id (fun v => ⟨v.1.val.val,v.2⟩)

theorem distinct (M : ℝ) : Function.Injective (L.place M) := by
  rintro (a|⟨q,v⟩) (b|⟨r,w⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have e : (⟨q.val.val,v⟩ : Σ i, L.atPrime i) = ⟨r.val.val,w⟩ := Sum.inr.inj h
    have eq : q = r := Subtype.ext (Fin.ext (congrArg Sigma.fst e))
    subst r
    congr
    exact eq_of_heq (Sigma.mk.inj e).2

def expand (M : ℝ) (X : Twist n S (L.At M)) : Twist n S L.All where
  unary i := Function.extend (L.place M) (X.unary i) 0
  rim := X.rim
  chord := X.chord

theorem expand_below {M : ℝ} {X Y : Twist n S (L.At M)} {A : Seam S G} (h : Below A X Y) :
    Below A (L.expand M X) (L.expand M Y) := by
  refine ⟨?_,h.2⟩
  intro i p
  by_cases hp : ∃ v, L.place M v = p
  · obtain ⟨v,rfl⟩ := hp
    simp only [expand,(L.distinct M).extend_apply]
    exact h.1 i v
  simp [expand,Function.extend,hp]

def Divisor (n : ℕ) (S : Type) :=
  {X : Twist n S L.All // ∃ M Y, L.expand M Y = X}

def atBand (M : ℝ) (X : Twist n S (L.At M)) : L.Divisor n S :=
  ⟨L.expand M X,M,X,rfl⟩

def unit (M : ℝ) : L.At M → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem normalized (h : ∑ v, L.archWeight v = 1) (M : ℝ) :
    ∑ v, (L.places M).β v * L.unit M v = 1 := by
  simp [places,unit,Fintype.sum_sum_type,h]

end Level

universe u v
abbrev Hfun (C : Type u) [Category.{v} C] [Abelian C] (j : ℤ) :=
  HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) j

structure Complexes (n : ℕ) (A : Seam S G) (L : Level G) where
  C : Type
  [cat : Category.{0} C]
  [abelian : Abelian C]
  len : Length C
  Big : Type u
  [bigCat : Category.{v} Big]
  [bigAb : Abelian Big]
  embed : C ⥤ Big
  [full : embed.Full]
  [faithful : embed.Faithful]
  [leftExact : PreservesFiniteLimits embed]
  [rightExact : PreservesFiniteColimits embed]
  R : L.Divisor n S → CochainComplex Big ℤ
  finite : ∀ X j, ∃ U, Nonempty (embed.obj U ≅ (Hfun Big j).obj (R X))
  up : ∀ {X Y : L.Divisor n S}, Below A X.val Y.val → (R X ⟶ R Y)
  ident : ∀ X, up (X:=X) (Y:=X) (Below.refl A _) = 𝟙 (R X)
  comp : ∀ {X Y Z : L.Divisor n S} (h : Below A X.val Y.val) (k : Below A Y.val Z.val),
    up h ≫ up k = up (h.trans k)
  inject : ∀ {X Y : L.Divisor n S} (h : Below A X.val Y.val), Mono ((Hfun Big 0).map (up h))
  amplitude : ∀ X j, j < 0 ∨ (n:ℤ)+3 < j → IsZero ((Hfun Big j).obj (R X))

attribute [instance] Complexes.cat Complexes.abelian Complexes.bigCat Complexes.bigAb
  Complexes.full Complexes.faithful Complexes.leftExact Complexes.rightExact
namespace Complexes
variable {A : Seam S G} {L : Level G} (R : Complexes n A L)

def H (X : L.Divisor n S) (j : ℤ) := (R.finite X j).choose

def compare (X : L.Divisor n S) (j : ℤ) :
    R.embed.obj (R.H X j) ≅ (Hfun R.Big j).obj (R.R X) :=
  (R.finite X j).choose_spec.some

theorem reflect_zero (X : L.Divisor n S) (j : ℤ)
    (h : IsZero ((Hfun R.Big j).obj (R.R X))) : IsZero (R.H X j) := by
  have m := h.of_iso (R.compare X j)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply R.embed.map_injective
  exact m.eq_of_src _ _

def transport {X Y : L.Divisor n S} (h : Below A X.val Y.val) :
    R.H X 0 ⟶ R.H Y 0 :=
  R.embed.preimage ((R.compare X 0).hom ≫ (Hfun R.Big 0).map (R.up h) ≫ (R.compare Y 0).inv)

theorem mapped {X Y : L.Divisor n S} (h : Below A X.val Y.val) :
    R.embed.map (R.transport (X:=X) (Y:=Y) h) =
      (R.compare X 0).hom ≫ (Hfun R.Big 0).map (R.up h) ≫ (R.compare Y 0).inv :=
  R.embed.map_preimage _

theorem transported_mono {X Y : L.Divisor n S} (h : Below A X.val Y.val) :
    Mono (R.transport (X:=X) (Y:=Y) h) := by
  apply R.embed.mono_of_mono_map
  rw [R.mapped]
  haveI := R.inject (X:=X) (Y:=Y) h
  infer_instance

def euler (X : L.Divisor n S) : ℝ :=
  ∑ j ∈ range (n+4), (-1:ℝ)^j * R.len.val (R.H X j)

def sections (M : ℝ) : SectionFunctor n A (L.At M) R.C where
  obj X := R.H (L.atBand M X) 0
  map {X Y} h := R.transport (X:=L.atBand M X) (Y:=L.atBand M Y) (L.expand_below h)
  mono {X Y} h := R.transported_mono (X:=L.atBand M X) (Y:=L.atBand M Y) (L.expand_below h)
  ident X := by
    apply R.embed.map_injective
    rw [R.mapped,R.ident]
    simp
  comp {X Y Z} h k := by
    apply R.embed.map_injective
    rw [CategoryTheory.Functor.map_comp,R.mapped,R.mapped,R.mapped,
      ← R.comp (X:=L.atBand M X) (Y:=L.atBand M Y) (Z:=L.atBand M Z)
        (L.expand_below h) (L.expand_below k),CategoryTheory.Functor.map_comp]
    simp

theorem independent (X : L.Divisor n S) (j : ℤ) (U : R.C)
    (e : R.embed.obj U ≅ (Hfun R.Big j).obj (R.R X)) :
    R.len.val U = R.len.val (R.H X j) :=
  R.len.iso (R.embed.preimageIso (e ≪≫ (R.compare X j).symm))

theorem outside (X : L.Divisor n S) (j : ℤ) (h : j < 0 ∨ (n:ℤ)+3 < j) :
    R.len.val (R.H X j) = 0 :=
  R.len.zero _ (R.reflect_zero X j (R.amplitude X j h))

theorem of_wide (X : L.Divisor n S)
    (w : ∀ j : ℕ, 0 < j → j ≤ n+3 → IsZero ((Hfun R.Big j).obj (R.R X))) :
    R.euler X = R.len.val (R.H X 0) := by
  rw [euler,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro j hj h
  have hj' := mem_range.mp hj
  rw [R.len.zero _ (R.reflect_zero X j (w j (by omega) (by omega))),mul_zero]

end Complexes
end ATG.Cycle.Fine
