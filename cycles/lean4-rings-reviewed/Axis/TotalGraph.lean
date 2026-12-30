import Axis.Counts
import Axis.Gamma

/-! Actual data on every pair. The summands are indexed by the
partition of all unordered pairs proved in Axis.Counts. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler

variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

namespace AllPairs

abbrev Outside (n : ℕ) (G : Type) := Extra n → Signed G

def parts (X : Div n L M) (b : Outside n G) : Label n → Signed G :=
  Sum.elim (Paper.side X) b

def Silent (D : Spectrum G Ω) (b : Outside n G) := ∀ e, D.fourier (b e) = 0

/-- No restrictions on thickness or mass. -/
def RimOnly (D : Spectrum G Ω) (X : Div n L M) (b : Outside n G) :=
  ∀ e : Label n, (∀ i, e ≠ Sum.inl (.inl i)) → D.fourier (parts X b e) = 0

theorem rim_iff (D : Spectrum G Ω) (X : Div n L M) (b : Outside n G) :
    RimOnly D X b ↔ Clean D X ∧ Silent D b := by
  constructor
  · intro h
    exact ⟨fun j => h (.inl (.inr j)) (by simp),fun e => h (.inr e) (by simp)⟩
  · rintro ⟨c,s⟩ ((i|j)|e) a
    · exact (a i rfl).elim
    · exact c j
    · exact s e

variable [MeasurableSpace G] [MeasurableSingletonClass G]
    (D : Spectrum G Ω) (X : Div n L M) (b : Outside n G)

def gamma : Graph.Edges (Edge n) := by
  classical
  exact (univ.filter fun e => Paper.transform D (parts X b e) ≠ 0).image key

def price (p : Finset (Edge n)) :=
  ∑ e, if key e = p then Paper.cost D (parts X b e) else 0

def adjusted (i : Edge n) :=
  (∑ v, (L.places M).β v * X.unary i v) +
  ∑ e, ((if (ordered e).1 = i then Paper.mu (parts X b e) else 0) +
    (if (ordered e).2 = i then Paper.nu (parts X b e) else 0))

def matching (A : Finset (Edge n)) := Graph.sum (adjusted X b) (price D X b) A (gamma D X b)

theorem graph_restrict (hb : Silent D b) : gamma D X b = Paper.gamma D X := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have u := (mem_filter.mp he).2
    rcases e with s|a
    · exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩
    · rw [Paper.transform_eq] at u
      exact (u (hb a)).elim
  · intro h
    obtain ⟨s,t,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨.inl s,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩,rfl⟩

theorem price_restrict (hb : Silent D b) : price D X b = Paper.price D X := by
  funext p
  unfold price
  rw [Fintype.sum_sum_type]
  have z (e : Extra n) : Paper.cost D (parts X b (.inr e)) = 0 := by
    change Paper.cost D (b e) = 0
    simp [Paper.cost_eq,quadratic,hb e,ATG.Spectral.hs]
  simp only [z,ite_self,sum_const_zero,add_zero]
  rfl


end AllPairs
end RimEuler
