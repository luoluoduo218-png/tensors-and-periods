import Axis.Universe

/-! The full graph read from the original packets. Compressing the poles
to uniform pins is at this point only a numerical identity for widths.
No relation between the two Euler values is postulated. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (X : Divisor n L)

def rim (i : Edge n) := X.profile (.inl (.inl i))
def fan (j : Fin n) := X.profile (.inl (.inr j))
def other (e : Extra n) := X.profile (.inr e)

def circle (D : Spectrum G Ω) :=
  ∀ e : Label n, (∀ i, e ≠ Sum.inl (.inl i)) → D.fourier (X.profile e) = 0

def pinTable : Div n L 0 :=
  ⟨fun i v => mass (X.pole i) * L.unit 0 v,rim X,fan X⟩

def pinOnly := embedTable (pinTable X) (other X)

theorem parts_table (X : Div n L M) (b : Outside n G) :
    (embedTable X b).profile = parts X b := by
  funext e; rcases e with (i|j)|a <;> rfl

theorem keep_profiles : (pinOnly X).profile = X.profile := by
  funext e; rcases e with (i|j)|a <;> rfl

theorem circle_table (D : Spectrum G Ω) :
    circle X D ↔ RimOnly D (pinTable X) (other X) := by
  unfold circle RimOnly
  rw [← parts_table,show embedTable (pinTable X) (other X) = pinOnly X from rfl,keep_profiles]

variable [MeasurableSpace G] [MeasurableSingletonClass G] (D : Spectrum G Ω)

def fees (S : Label n → Signed G) (i : Edge n) :=
  ∑ e, ((if (ordered e).1 = i then Paper.mu (S e) else 0) +
    (if (ordered e).2 = i then Paper.nu (S e) else 0))

def widthsOf (i : Edge n) := mass (X.pole i) + fees X.profile i

def graph : Graph.Edges (Edge n) := by
  classical
  exact (univ.filter fun e => Paper.transform D (X.profile e) ≠ 0).image key

def energy (p : Finset (Edge n)) :=
  ∑ e, if key e = p then Paper.cost D (X.profile e) else 0

def poly (A : Finset (Edge n)) :=
  Graph.sum (widthsOf X) (energy X D) A (graph X D)

omit [MeasurableSingletonClass G] in
theorem simple : Graph.simple (graph X D) := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  exact card_pair (forward e).ne

omit [MeasurableSingletonClass G] in
theorem widths_table (x : Div n L M) (b : Outside n G) :
    widthsOf (embedTable x b) = adjusted x b := by
  funext i
  rw [widthsOf,parts_table]
  exact congrArg (· + _) (from_mass L M (x.unary i))

omit [MeasurableSingletonClass G] in
theorem graph_table (x : Div n L M) (b : Outside n G) :
    graph (embedTable x b) D = gamma D x b := by
  unfold graph
  rw [parts_table]
  rfl

omit [MeasurableSingletonClass G] in
theorem poly_table (x : Div n L M) (b : Outside n G) (A : Finset (Edge n)) :
    poly (embedTable x b) D A = matching D x b A := by
  rw [poly,widths_table,graph_table]
  unfold energy
  rw [parts_table]
  rfl

omit [MeasurableSingletonClass G] in
theorem widths_keep (h : ∑ v, L.archWeight v = 1) :
    widthsOf (pinOnly X) = widthsOf X := by
  funext i
  rw [widthsOf,keep_profiles,widthsOf]
  congr 1
  rw [pinOnly,embedTable,show (embedPlaces _ _).pole i =
    fromTable L 0 ((pinTable X).unary i) from rfl,from_mass]
  simp only [Paper.mass,pinTable,mul_left_comm ((L.places 0).β _) (mass (X.pole i)),← mul_sum,
    L.normalized h,mul_one]

omit [MeasurableSingletonClass G] in
theorem graph_keep : graph (pinOnly X) D = graph X D := by
  unfold graph
  rw [keep_profiles]

omit [MeasurableSingletonClass G] in
theorem poly_keep (h : ∑ v, L.archWeight v = 1) (A : Finset (Edge n)) :
    poly (pinOnly X) D A = poly X D A := by
  rw [poly,widths_keep _ h,graph_keep]
  unfold energy
  rw [keep_profiles]
  rfl

theorem breaks_at (u : circle X D) (i : Edge n) :
    Graph.forest (Graph.subgraph (graph X D) (univ.erase i)) := by
  rw [← graph_keep,pinOnly,graph_table]
  exact AllPairs.breaks _ _ ((circle_table X D).mp u) i

theorem broken (u : circle X D) (i : Edge n) (z : D.fourier (rim X i) = 0) :
    Graph.forest (graph X D) := by
  rw [← graph_keep,pinOnly,graph_table]
  exact AllPairs.missing _ _ ((circle_table X D).mp u) i z

end RimEuler.Cells
