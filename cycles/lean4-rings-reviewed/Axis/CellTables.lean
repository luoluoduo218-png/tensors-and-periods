import Axis.PinCells

/-! Simultaneous tables for the place parts of any finite collection
of poles, even when presented on different supports. The time part is left intact. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic SlotBridge
namespace RimEuler.Cells
open AllPairs
variable {G Ω : Type} [Group G] [Fintype G] {L : Level G} {n : ℕ} {M : ℝ}

variable (P : Pole L)

def pinPart (P : Pole L) : Pole L := ⟨_,in_span L _ (regular P).1⟩
def anchor (P : Pole L) := P - pinPart P

omit [Fintype G] in
theorem split_parts :
    P = pinPart P + anchor P ∧
    (∀ v, (anchor P).val (.inl v) = 0) ∧
    (∀ w, (anchor P).val (.inr w) = P.val (.inr w)) := by
  simp [anchor,pinPart]

theorem effective_mass (p : Effective P) : 0 ≤ mass P := by
  have a (v : L.All) : 0 ≤ placeWeight L v := by
    rcases v with v | ⟨q,v⟩
    · exact L.archNN v
    · exact L.primeNN q v
  exact add_nonneg (tsum_nonneg fun v => mul_nonneg (a v) (p _))
    (div_nonneg (sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => p _) (by positivity))

theorem mass_mono (Q : Pole L) (h : ∀ t, P.val t ≤ Q.val t) : mass P ≤ mass Q := by
  have e := effective_mass (Q-P) fun t => sub_nonneg.mpr (h t)
  rwa [mass_sub,sub_nonneg] at e

def index (v : L.All) : ℕ := Sum.elim (fun _ => 0) Sigma.fst v

def entries (P : Pole L) (m : ℝ) (v : L.At m) := P.val (.inl (L.place m v))

theorem on_table (m : ℝ)
    (covers : ∀ v : L.All, P.val (.inl v) ≠ 0 → ∃ x, L.place m x = v) :
    fromTable L m (entries P m) = pinPart P := by
  classical
  apply Subtype.ext
  funext t
  rcases t with v|w
  · by_cases e : ∃ x, L.place m x = v
    · obtain ⟨x,rfl⟩ := e
      simp [fromTable,pinPart,(L.distinct m).extend_apply,entries]
    have z : P.val (.inl v) = 0 := not_ne_iff.mp (mt (covers v) e)
    simp [fromTable,pinPart,Function.extend,e,z]
  · rfl

theorem simultaneous {I : Type} [Fintype I]
    (pr : ∀ q, L.atPrime q → q.Prime) (B : I → Pole L) :
    ∃ m₀ : ℝ, ∀ m ≥ m₀, ∀ i,
      fromTable L m (entries (B i) m) = pinPart (B i) ∧
      B i = fromTable L m (entries (B i) m) + anchor (B i) ∧
      mass (B i) = Paper.mass L m (entries (B i) m) + mass (anchor (B i)) := by
  classical
  let S := univ.biUnion (fun i => (regular (B i)).1.toFinset)
  let N := S.sup index
  refine ⟨N,?_⟩
  intro m hm i
  have r : (N:ℝ) ≤ primeLimit m :=
    calc
      _ ≤ 2*m+1 := by linarith [show (0:ℝ) ≤ N by positivity]
      _ ≤ Real.exp (2*m) := Real.add_one_le_exp _
      _ ≤ _ := Nat.le_ceil _
  have f : fromTable L m (entries (B i) m) = pinPart (B i) := by
    apply on_table
    rintro (w|⟨q,v⟩) z
    · exact ⟨.inl w,rfl⟩
    have t : Sum.inr ⟨q,v⟩ ∈ S := mem_biUnion.mpr ⟨i,mem_univ _,(Set.Finite.mem_toFinset _).mpr z⟩
    have k : q ≤ N := le_sup (f:=index) t
    have a : N ≤ primeLimit m := by exact_mod_cast r
    let p : Primes m := ⟨⟨q,Nat.lt_succ_of_le (k.trans a)⟩,pr q v⟩
    exact ⟨.inr ⟨p,v⟩,rfl⟩
  have d : B i = fromTable L m (entries (B i) m) + anchor (B i) := by
    rw [f]; exact (split_parts _).1
  exact ⟨f,d,(congrArg mass d).trans ((mass_add _ _).trans
    (congrArg (· + _) (from_mass _ _ _)))⟩

end RimEuler.Cells
