import Pad.Interpolation

/-! An independent expanded reading of the interpolation estimate.
There is no decay premise on P. Derivative inequalities at T+x imply it.
Pointwise vanishing off a closed set agrees with topological support. -/
set_option autoImplicit false
noncomputable section
open Real Set
open scoped ContDiff
namespace Quantitative

variable {G : Type} {a b c T : ℝ} {E : Set ℝ} {k : ℕ}
  {C : ℕ → ℝ} {f P : Test G}

theorem support_iff (hE : IsClosed E) :
    (∀ g, tsupport (P g) ⊆ E) ↔ ∀ g x, x ∉ E → P g x = 0 := by
  constructor
  · intro h g x hn
    exact by_contra fun hx => hn (h g (subset_tsupport _ hx))
  · intro h g
    apply closure_minimal _ hE
    exact fun x hx => by_contra fun hn => hx (h g x hn)

theorem product_support [TopologicalSpace G] (hE : IsClosed E) :
    tsupport (fun p : ℝ × G => P p.2 p.1) ⊆ E ×ˢ Set.univ ↔
      ∀ g, tsupport (P g) ⊆ E := by
  rw [support_iff hE]
  constructor
  · intro h g x hn
    exact by_contra fun hx => hn (h (subset_tsupport _ (show (x,g) ∈
      Function.support (fun p : ℝ × G => P p.2 p.1) from hx))).1
  · intro h
    apply closure_minimal _ (hE.prod isClosed_univ)
    exact fun p hx => ⟨by_contra fun hn => hx (h _ _ hn),mem_univ _⟩

def WrittenOutput (a b T : ℝ) (E : Set ℝ) (k : ℕ) (C : ℕ → ℝ) (f P : Test G) :=
  (∀ g, ContDiff ℝ ∞ (P g)) ∧ (∀ g t, 0 ≤ P g t) ∧ (∀ g t, t ∉ E → P g t = 0) ∧
  ∀ j n, n ≤ j → ∀ g x, exp (b * |x|) * |iteratedDeriv n (P g) (T+x)| ≤
    C j * exp (a * |T|) * paperSize a (j+k) f

theorem written_iff [Nonempty G] (hb : 0 < b) (hE : IsClosed E) :
    WrittenOutput a b T E k C f P ↔ Output a b T E k C f P := by
  have d (n : ℕ) (g : G) (x : ℝ) :
      sample b (shift T P) n g x = exp (b * |x|) * |iteratedDeriv n (P g) (T+x)| := by
    rw [sample,show iteratedDeriv n (shift T P g) x = iteratedDeriv n (P g) (T+x) from
      congrFun (iteratedDeriv_comp_const_add n (P g) T) x]
  constructor
  · rintro ⟨h,hp,hs,H⟩
    have bound (j : ℕ) : C j * exp (a * |T|) * paperSize a (j+k) f ∈
        upperBounds (values b j (shift T P)) := by
      rintro _ ⟨n,hn,g,x,rfl⟩
      rw [d]
      exact H _ _ hn g x
    have ht : Decay b (shift T P) := ⟨hb,fun g =>
      (h g).comp (contDiff_const.add contDiff_id),fun j => ⟨_,bound j⟩⟩
    refine ⟨(decay_shift_iff T).mp ht,hp,(support_iff hE).mpr hs,fun j => ?_⟩
    rw [← ht.size_eq]
    exact csSup_le (populated ..) (bound j)
  · intro h
    refine ⟨h.smoothDecay.smooth,h.nonnegative,(support_iff hE).mp h.supported,?_⟩
    intro j n hn g x
    have H := h.smoothDecay.shifted T
    rw [← d]
    exact (le_csSup (H.finite j) (term hn g x)).trans ((H.size_eq j).trans_le (h.estimate j))

def WrittenAt (R : Test G → Test G → Prop) (a b c : ℝ) (k : ℕ) (C : ℕ → ℝ) :=
  ∀ T E, Room c T E → ∀ f, (∀ g, ContDiff ℝ ∞ (f g)) → (∀ n, BddAbove (rows a f n)) →
    ∃ P, WrittenOutput a b T E k C f P ∧ R P f

theorem written_at_iff [Nonempty G] {R S : Test G → Test G → Prop}
    (ha : 0 < a) (hb : 0 < b)
    (m : ∀ P f, Decay b P → Decay a f → (R P f ↔ S P f)) :
    WrittenAt R a b c k C ↔ Interpolate S a b c k C := by
  constructor
  · intro h T E he f hf
    obtain ⟨p,hp,hm⟩ := h T E he f hf.smooth hf.rows_bounded
    have e := (written_iff hb he.closed).mp hp
    exact ⟨p,e,(m p f e.smoothDecay hf).mp hm⟩
  · intro h T E he f sm rows
    have hf : Decay a f := ⟨ha,sm,(finite_iff ..).mpr rows⟩
    obtain ⟨p,hp,hm⟩ := h T E he f hf
    exact ⟨p,(written_iff hb he.closed).mpr hp,(m p f hp.smoothDecay hf).mpr hm⟩

end Quantitative
