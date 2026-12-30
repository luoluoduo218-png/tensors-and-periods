import Axis.Primary
import Axis.Energy

/-! Actual finite totally complex Galois layer, including the precise
equivalence of null packets and zero energy wherever it is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory Category Limits Finset NumberField SlotBridge
open ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields
open Quantitative

namespace RimEuler
attribute [local instance] discrete atoms
variable {K J : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    [Fintype J] {U : Models K J} {F : Models.Continuation U} {n : ℕ} {M : ℝ}
    {R : Complexes n (seam (Gal K)) (level K)}

namespace AllPairs

variable (X : Div n (level K) M) (b : Outside n (Gal K))

def zeroOutside (F : Models.Continuation U) : Prop :=
  ∀ e : Label n, (∀ i, e ≠ Sum.inl (.inl i)) → Paper.cost F.spectrum (parts X b e) = 0

theorem read_price (F : Models.Continuation U) (e : Label n) :
    price F.spectrum X b (key e) = Paper.cost F.spectrum (parts X b e) := by
  simp [price,key_injective.eq_iff]

theorem packet_graph (F : Models.Continuation U) (e : Label n) :
    key e ∈ gamma F.spectrum X b ↔ F.spectrum.fourier (parts X b e) ≠ 0 := by
  classical
  simp [gamma,mem_image,key_injective.eq_iff,Paper.transform_eq]

theorem by_energy (Z : ZeroCount F) (e : Label n) :
    key e ∈ gamma F.spectrum X b ↔ 0 < price F.spectrum X b (key e) := by
  rw [packet_graph,read_price]
  have t : 0 ≤ Paper.cost F.spectrum (parts X b e) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
  exact ⟨fun h => lt_of_le_of_ne t (fun z => h ((field_null Z _).mp z.symm)),
    fun h z => h.ne' ((field_null Z _).mpr z)⟩

theorem rim_energy (Z : ZeroCount F) : zeroOutside X b F ↔ RimOnly F.spectrum X b :=
  ⟨fun h e i => (field_null Z _).mp (h e i),fun h e i => (field_null Z _).mpr (h e i)⟩

variable (S : System n (level K)) (u : RimOnly F.spectrum X b)
include u

theorem arithmetic_data (f : ForestTheorem S F.spectrum) (d : EffectiveTheorem S F.spectrum) :
    EulerData (core S b X.chord).diagram F.spectrum (normalization S) :=
  third (arch_total (K:=K)) f d X b u

theorem arithmetic_cone (k : UnitSections S) (a : ActiveTheorem S F.spectrum) :
    EulerData (core S b X.chord).diagram F.spectrum (normalization S) :=
  third_by_cone (arch_total (K:=K)) X b u k a

theorem arithmetic_zero (Z : ZeroCount F) (f : ForestTheorem S F.spectrum)
    (i : Edge n) (z : Paper.cost F.spectrum (X.rim i) = 0) :
    HasSum (term S X b) (normalization S * matching F.spectrum X b univ) :=
  original_forest f X b u i ((field_null Z _).mp z)

end AllPairs
end RimEuler
