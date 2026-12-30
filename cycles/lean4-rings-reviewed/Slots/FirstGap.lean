import Slots.Surjection
import Slots.Raw
import Slots.Width
import Slots.Zigzag

/-! 独立的相对定理。统一加宽和四条商映射都不要求欧拉数公式、
删点公式、解析延拓、零点计数或插值的定量界。这里只对实际的
守卫链取结论，省去旧接口在使用时再提供的共同单位、费用两个条件。 -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic
namespace SlotBridge

variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ} {D : Spectrum G Ω}
    {L : Level G} {R : Complexes n (seam G) L}

theorem allow_of_padding {B : Control D} (T : Padding B) :
    ∀ x, ∃ y, Allowance D x y :=
  fun x => ⟨_,(T.allowance x).choose_spec.1⟩

/-- 对每个缝剖面有一份额度即可。带内有限多个角点同时变宽。 -/
theorem widen_without_euler (available : ∀ x, ∃ y, Allowance D x y)
    (wide : Inertia R D) (h : ∑ i, L.archWeight i = 1)
    (c : Signed G) (M : ℝ) (hc : (seam G).cut c)
    (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (b : Edge n → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t, r ≤ t →
      ((board Y (L.unit M) (lifted b t) (functions_spec G)).chain R).Upper := by
  choose y hy using available
  let x := Y.atSet (L.unit M) b
  let need (p : Finset (Tag n) × Edge n) :=
    incident (y ∘ (x p.1).rim) (y ∘ (x p.1).chord) p.2 - widthAt L M (x p.1) p.2
  obtain ⟨r,pos,bound⟩ := widen need
  refine ⟨r,pos,?_⟩
  intro t ht U
  let X := Y.atSet (L.unit M) (lifted b t) U
  apply wide M X
  refine ⟨y ∘ X.rim,y ∘ X.chord,fun i => hy _,fun j => hy _,?_⟩
  intro i
  have lim : incident (y ∘ (x U).rim) (y ∘ (x U).chord) i - widthAt L M (x U) i ≤ t :=
    (bound (U,i)).trans ht
  have gain : widthAt L M X i = widthAt L M (x U) i + t := by
    unfold widthAt X x Family.atSet
    rw [unary_eq _ _ _ _ _ _ _ (L.normalized h M),unary_eq _ _ _ _ _ _ _ (L.normalized h M)]
    simp only [twist,lifted]
    ring
  rw [gain,add_comm]
  exact sub_le_iff_le_add.mp lim

/-- 第一缺口。所有结论同时对一个公共加宽后的图成立。
四条商映射均由此定理给出，不出现在任何输入字段中。 -/
theorem first_gap (Q : Raw n (seam G) L) (available : ∀ x, ∃ y, Allowance D x y)
    (wide : Inertia Q.diagram D) (orig : Original Q.diagram (functions_spec G))
    (h : ∑ i, L.archWeight i = 1) (c : Signed G) (M : ℝ) (hc : (seam G).cut c)
    (wc : window (seam G) c (-M) (-1))
    (Y : Family n ((L.places M).atlas (seam G) (functions_spec G) c M hc wc))
    (ch : Chain (seam G) (atEdge Y.d) Y.h (n+1)) (b : Edge n → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t, r ≤ t →
      let P := board Y (L.unit M) (lifted b t) (functions_spec G)
      let W := P.small Q.diagram
      (P.chain Q.diagram).Upper ∧
      (∀ s, Nonempty (Link.Comparison (P.link Q.diagram) s)) ∧
      (∀ s : List (Tag n), s.Nodup →
        ∃ ok : Permitted (seam G) (s.map P.part),
          Nonempty (Canonical P Q.diagram (functions_spec G) s ok)) ∧
      (∀ i < n+2, ∀ U, Mono (W.rise U (edges (edgeTag n) i) (edgeTag n i))) ∧
      Mono (W.rise ∅ (edges (edgeTag n) (n+2)) (lastTag n true)) ∧
      (∀ i < n+1, W.rise ∅ {guardTag n i,edgeTag n (i+1)} (guardTag n (i+1)) = 0) ∧
      W.rise ∅ {guardTag n (n+1),lastTag n false} (lastTag n true) = 0 ∧
      Propagation.Result P Q.diagram (functions_spec G)
        (all_effective Y (L.unit M) (lifted b t) (functions_spec G)) := by
  obtain ⟨r,hr,upper⟩ := widen_without_euler available wide h c M hc wc Y b
  refine ⟨r,hr,?_⟩
  intro t ht
  let F := functions_spec G
  let u := L.unit M
  let P := board Y u (lifted b t) F
  let w := upper t ht
  have fr := orig.frame
  have join : Propagation.Step (P.small Q.diagram) := fun i hi =>
    fr.join F c M hc wc Y u _ w i hi (absoluteLabels _ (ch.step i hi))
  have stop : Propagation.Stop (P.small Q.diagram) :=
    fr.closePair F c M hc wc Y u _ w
      (((L.places M).atlas (seam G) F c M hc wc).pays Y.pay)
  exact ⟨w,fun s => ⟨(P.link Q.diagram).compare w s⟩,
    fun s nd => ⟨all_effective Y u _ F s,⟨canonical P Q.diagram F s _ nd w⟩⟩,
    fr.path F c M hc wc Y u _ w,
    fr.pin F c M hc wc Y u _ w,
    join,stop,Propagation.result P Q.diagram F _ w join stop⟩

end SlotBridge
