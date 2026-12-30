import Conv.Fourier
import ATG.Quantities

/-! Left-associated convolution of the path, excluding the closing edge.
The path estimates use no property of the Euler characteristic. -/
set_option autoImplicit false
noncomputable section
open Finset ATG.Cycle.Fine.Analytic
open ATG.Cycle (Edge)
open ATG.Cycle.Fine (atEdge atPath close)

namespace RingPaper
variable {G Ω : Type} [Group G] [Fintype G] {n : ℕ}

def chain (e : ℕ → Signed G) : ℕ → Signed G
  | 0 => e 0
  | k+1 => conv (chain e k) (e (k+1))

def path (x : Edge n → Signed G) : Signed G := chain (atEdge x) (n+1)

theorem chain_le (E : Signed G → ℝ) (hn : ∀ a, 0 ≤ E a)
    (sub : ∀ a b, E (conv a b) ≤ E a * E b) (e : ℕ → Signed G) (k : ℕ) :
    E (chain e k) ≤ ∏ i : Fin (k+1), E (e i) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,Fin.prod_univ_castSucc]
    exact (sub _ _).trans (mul_le_mul_of_nonneg_right ih (hn _))

theorem path_le (E : Signed G → ℝ) (hn : ∀ a, 0 ≤ E a)
    (sub : ∀ a b, E (conv a b) ≤ E a * E b) (x : Edge n → Signed G) :
    E (path x) ≤ ∏ i : Fin (n+2), E (x i.castSucc) := by
  simpa only [atPath] using chain_le E hn sub (atEdge x) (n+1)

theorem chain_mass (m : Signed G → ℝ) (h : ∀ a b, m (conv a b) = m a * m b)
    (e : ℕ → Signed G) (k : ℕ) : m (chain e k) = ∏ i : Fin (k+1), m (e i) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,h,ih,Fin.prod_univ_castSucc (n:=k+1)]
    rfl

theorem path_mass (m : Signed G → ℝ) (h : ∀ a b, m (conv a b) = m a * m b)
    (x : Edge n → Signed G) :
    m (path x) = ∏ i : Fin (n+2), m (x i.castSucc) := by
  simpa only [atPath] using chain_mass m h (atEdge x) (n+1)

variable (D : Spectrum G Ω)

theorem fourier_chain (e : ℕ → Signed G) (k : ℕ) (z : Ω) :
    D.fourier (chain e k) z =
      (List.ofFn (fun i : Fin (k+1) => D.fourier (e i.rev.val) z)).prod := by
  induction k with
  | zero => simp [chain,List.ofFn_succ]
  | succ k ih =>
    rw [chain,fourier_conv,ih,List.ofFn_succ,List.prod_cons]
    simp

theorem fourier_path (x : Edge n → Signed G) (z : Ω) :
    D.fourier (path x) z =
      (List.ofFn (fun i : Fin (n+2) => D.fourier (x i.rev.castSucc) z)).prod := by
  simpa only [atPath] using fourier_chain D (atEdge x) (n+1) z

theorem path_trace (x : Edge n → Signed G) (z : Ω) :
    (List.ofFn (fun i : Edge n =>
      if i = 0 then Matrix.conjTranspose (D.fourier (x i.rev) z)
      else D.fourier (x i.rev) z)).prod.trace =
    (Matrix.conjTranspose (D.fourier (x (close n)) z) * D.fourier (path x) z).trace := by
  rw [fourier_path,List.ofFn_succ,List.prod_cons]
  simp only [Fin.rev_zero, Fin.rev_succ, Fin.succ_ne_zero,if_false,if_true,close]

end RingPaper
