import Slots.Frame
import Slots.Reindex

/-! First volume hypotheses on arbitrary divisors and unlabelled slots.
A guard moves D−G to D. Quantifying over D gives the same rule as
quantifying over the lower twist. Only cohomology maps vanish. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits CochainComplex Finset ATG.Cycle ATG.Cycle.Fine
namespace SlotBridge

variable {S G I : Type} [AddCommGroup S] [Group G] {A : Seam S G} {n : ℕ}
    {D : Type*} [Category D] [Abelian D]

theorem Piece.Leaves.permitted {s : List (Piece n S I)} (f : Piece.Leaves A s) :
    Permitted A s := by
  induction f with
  | nil => simp [Permitted]
  | node _ hx _ ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact ih p h

theorem Piece.Forest.permitted {s : List (Piece n S I)} (f : Piece.Forest A s) :
    Permitted A s := by
  cases f with
  | bare h => exact h.permitted
  | one _ _ h hp =>
    intro p k
    rcases List.mem_cons.mp k with rfl | k
    · exact hp
    · exact h.permitted p k

theorem two_ok {a b : Piece n S I} (ha : a.Effective A) (hb : b.Effective A) :
    Permitted A [a,b] := by
  simpa [Permitted] using And.intro ha hb

def IsGuard (R : Twists n A I D) (F : Functions A) (a b g : Piece n S I) : Prop :=
  ∀ (X : Twist n S I) (ok : Permitted A [a,b]) (hg : g.Effective A) (j : ℤ),
    (H D j).map ((R.slot F [a,b] ok).step F hg X) = 0

variable [Fintype G] {L : Level G} {M : ℝ}

structure Original (R : Complexes n A L) (F : Functions A) : Prop where
  forest : ∀ {M : ℝ} (X : Twist n S (L.At M)) (s : List (Piece n S (L.At M)))
    (f : Piece.Forest A s) (j : ℤ), j < 0 →
    IsZero ((H R.Big j).obj (((model R M).slot F s f.permitted).obj X))
  rule3 : ∀ {M : ℝ} (a b g : Piece n S (L.At M)),
    PaidContact L A M a b g → IsGuard (model R M) F a b g
  rule4 : ∀ {M : ℝ} (a b g : Piece n S (L.At M)),
    ThreeAxes A a b g → IsGuard (model R M) F a b g

variable {R : Complexes n A L} {F : Functions A}

theorem Board.of_guard (B : Board n A (L.At M)) (a b g : Tag n)
    (nd : [a,b,g].Nodup)
    (ha : (B.part a).Effective A) (hb : (B.part b).Effective A) (hg : (B.part g).Effective A)
    (vanish : IsGuard (model R M) F (B.part a) (B.part b) (B.part g)) : Guards R B a b g := by
  have ab : [a,b].Nodup := by simp_all [List.nodup_cons]
  have fresh : g ∉ Link.labels [a,b] := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    simp [Link.labels,Ne.symm nd.1.2,Ne.symm nd.2.1]
  have ok : Permitted A ([a,b].map B.part) := two_ok ha hb
  let v := B.reindex R F [a,b] ab ok
  have e := v.align F fresh hg (T:=∅) (by simp)
  intro j
  have eq := congrArg (fun f => (H R.Big j).map f) e
  simp only [Functor.map_comp] at eq
  have z := vanish (B.corner ∅) ok hg j
  rw [show (H R.Big j).map
      (((model R M).slot F ([a,b].map B.part) ok).step F hg (B.corner ∅)) = 0 from z,
      comp_zero] at eq
  exact (cancel_mono ((H R.Big j).map (v.iso ∅ (by simp)).hom)).mp
    (eq.trans (zero_comp).symm)

theorem PaidContact.ok {a b g : Piece n S (L.At M)} (p : PaidContact L A M a b g) :
    a.Effective A ∧ b.Effective A ∧ g.Effective A := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,ha,hb,_,c⟩ := p
  refine ⟨ha,hb,fun v => ?_⟩
  simpa only [extend_at] using c.effective (L.place M v)

omit [Fintype G] in
theorem ThreeAxes.ok {a b g : Piece n S I} (p : ThreeAxes A a b g) :
    a.Effective A ∧ b.Effective A ∧ g.Effective A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,ha,hb,hg,_⟩ := p
  exact ⟨ha,hb,hg⟩

/-- The three inputs of the labelled proof are consequences. -/
theorem Original.frame (o : Original R F) : SlotBridge.Frame R where
  forest B U s nd clean f j hj :=
    (o.forest (B.corner U) _ f j hj).of_iso
      ((H R.Big j).mapIso ((B.reindex R F s nd f.permitted).iso U clean))
  rule3 B a b g nd p :=
    B.of_guard a b g nd p.ok.1 p.ok.2.1 p.ok.2.2 (o.rule3 _ _ _ p)
  rule4 B a b g nd p :=
    B.of_guard a b g nd p.ok.1 p.ok.2.1 p.ok.2.2 (o.rule4 _ _ _ p)

end SlotBridge
