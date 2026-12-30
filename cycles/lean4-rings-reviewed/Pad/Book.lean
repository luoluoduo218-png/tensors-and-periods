import Pad.Written

/-! Literal Vol. I input with the product integral, the inverse matrix and
the weighted derivative bounds. No auxiliary estimates are assumed. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ATG ATG.Cycle.Fine.Analytic
namespace Quantitative

variable {G Ω : Type} [Group G] {m : ℕ}

theorem inverse_matrix (ρ : G →* Spectral.Mat m) (g : G) :
    (ρ g)⁻¹ = ρ g⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul,inv_mul_cancel,map_one]

variable [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {a b : ℝ} {f P : Test G} (D : Spectrum G Ω)

def bookFourier (f : Test G) (z : Ω) : Spectral.Mat (D.dim z) :=
  fun i j => ∫ p : ℝ × G, (f p.2 p.1 : ℂ) * Complex.exp (Complex.I * D.freq z * p.1) *
      (D.rep z p.2)⁻¹ i j ∂volume.prod (dg G)

theorem book_packet (h : Decay a f) (z : Ω) :
    bookFourier D f z = packet D f z := by
  ext i j : 2
  rw [← packet_prod D h]
  unfold bookFourier
  simp only [inverse_matrix,mul_comm (_ : ℂ) (Complex.exp _)]

def BookMatch (P f : Test G) := ∀ z, bookFourier D P z = bookFourier D f z

theorem book_matches (hp : Decay b P) (hf : Decay a f) :
    BookMatch D P f ↔ SamePacket D P f := by
  simp only [BookMatch,book_packet D hp,book_packet D hf,SamePacket]
  exact ⟨fun h => funext h,fun h => congrFun h⟩

def Book2283 : Prop :=
  ∀ a b c, 0 < a → a < 1/2 → 1/2 < b → 1 ≤ c →
    ∃ k C, WrittenAt (BookMatch D) a b c k C

theorem book_iff : Book2283 D ↔ VolumeI D := by
  have e (a b c : ℝ) (ha : 0 < a) (hb : 1/2 < b) :
      (∃ k C, WrittenAt (BookMatch D) a b c k C) ↔
      ∃ k C, Interpolate (SamePacket D) a b c k C :=
    exists_congr fun _ => exists_congr fun _ =>
      written_at_iff ha (by linarith) (fun _ _ => book_matches D)
  exact ⟨fun h a b c ha ha' hb hc => (e a b c ha hb).mp (h a b c ha ha' hb hc),
    fun h a b c ha ha' hb hc => (e a b c ha hb).mpr (h a b c ha ha' hb hc)⟩

theorem masses_prod (x : Signed G) :
    (seam G).μ x = (∫ p : ℝ × G, (x p.2).val p.1 ∂volume.prod (dg G)) ∧
    (seam G).ν x = (∫ p : ℝ × G, exp p.1 * (x p.2).val p.1 ∂volume.prod (dg G)) := by
  constructor
  · simpa only [zero_mul,exp_zero,one_mul] using
      (average_prod x (s:=0) ⟨le_rfl,zero_le_one⟩).symm
  · simpa only [one_mul] using (average_prod x (s:=1) ⟨zero_le_one,le_rfl⟩).symm

end Quantitative
