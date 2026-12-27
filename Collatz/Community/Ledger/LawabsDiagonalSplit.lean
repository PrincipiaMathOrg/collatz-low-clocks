import Mathlib
import Collatz.Community.Ledger.AlphaInfRetention

/-!
# Lawabs diagonal split `L_m <= sum_{k<m} p_k + R_m` + alpha tail

Abstract finite lemmas (thinking-g slices 37-42).  With
`law_j` a law sequence, `linf` a stationary vector,
`g_k = (Pb - R) (R^k f)`, `p_k = linf . |g_k|` entrywise,
`L_m = sum_{j<m} law_j . |g_{m-1-j}|` and
`R_m = sum_{j<m} |law_j - linf| . |g_{m-1-j}|`, the diagonal
split bounds `L_m` by `sum_{k<m} p_k + R_m` (not the
double-counting `sum p + sum r` shape).  Also: the alpha tail
under sign-constant `c_k`, and a finite edge split for `R_m`
with explicit per-edge bounds (the finite form of the sup
statement).

Explicit hypotheses only: no census constants, no
product-geometric/QSD envelope, no numeric claim; persistence
and instantiation are not established.
-/

namespace LawabsDiagonalSplit

open Finset Matrix

/-- Entrywise-abs pairing `v . |w|`. -/
def absPair {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * |w i|

/-- (1) Diagonal split: `L_m <= sum_{k<m} p_k + R_m`, where
`L_m = sum_{j<m} law_j . |g_{m-1-j}|`,
`p_k = linf . |g_k|`, `R_m = sum_{j<m} |law_j-linf| . |g_{m-1-j}|`.
No nonnegativity is needed: pointwise
`law * |g| <= linf * |g| + |law - linf| * |g|`. -/
theorem diagonal_split {n : ℕ} (law : ℕ → Fin n → ℝ)
    (linf : Fin n → ℝ) (g : ℕ → Fin n → ℝ) (m : ℕ) :
    (∑ j ∈ range m, absPair (law j) (g (m - 1 - j)))
      ≤ (∑ k ∈ range m, absPair linf (g k))
        + ∑ j ∈ range m,
            absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) := by
  have hterm : ∀ j ∈ range m,
      absPair (law j) (g (m - 1 - j))
        ≤ absPair linf (g (m - 1 - j))
          + absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) := by
    intro j _
    unfold absPair
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h : law j i ≤ linf i + |law j i - linf i| := by
      have := le_abs_self (law j i - linf i)
      linarith
    have := mul_le_mul_of_nonneg_right h (abs_nonneg (g (m - 1 - j) i))
    linarith [this]
  calc (∑ j ∈ range m, absPair (law j) (g (m - 1 - j)))
      ≤ ∑ j ∈ range m, (absPair linf (g (m - 1 - j))
          + absPair (fun i => |law j i - linf i|) (g (m - 1 - j))) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ range m, absPair linf (g (m - 1 - j)))
          + ∑ j ∈ range m,
              absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) :=
        Finset.sum_add_distrib
    _ = (∑ k ∈ range m, absPair linf (g k))
          + ∑ j ∈ range m,
              absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) := by
        congr 1
        exact Finset.sum_range_reflect (fun k => absPair linf (g k)) m

/-- (2) `c_k = alpha_k - alpha_{k+1}` (composed from the landed
`AlphaInfRetention.c_eq_alpha_sub`, not duplicated). -/
theorem c_eq_alpha_sub {n : ℕ} (Pb R : Matrix (Fin n) (Fin n) ℝ)
    (linf f : Fin n → ℝ) (hlinf : linf ᵥ* Pb = linf) (k : ℕ) :
    linf ⬝ᵥ ((Pb - R) *ᵥ (R ^ k *ᵥ f))
      = linf ⬝ᵥ (R ^ k *ᵥ f) - linf ⬝ᵥ (R ^ (k + 1) *ᵥ f) :=
  AlphaInfRetention.c_eq_alpha_sub Pb R linf f hlinf k

/-- (3) Finite alpha tail: if `p_k <= ratio * |c_k|` with
`c_k = alpha_k - alpha_{k+1}` sign-constant on `K <= k < N`
(stated exactly as the disjunction below) and `0 <= ratio`,
then `sum_{K<=k<N} p_k <= ratio * |alpha_K - alpha_N|`. -/
theorem alpha_tail_finite (p alpha : ℕ → ℝ) (ratio : ℝ)
    (hratio : 0 ≤ ratio) (K N : ℕ) (hKN : K ≤ N)
    (hp : ∀ k, K ≤ k → k < N → p k ≤ ratio * |alpha k - alpha (k + 1)|)
    (hsign : (∀ k, K ≤ k → k < N → 0 ≤ alpha k - alpha (k + 1)) ∨
      (∀ k, K ≤ k → k < N → alpha k - alpha (k + 1) ≤ 0)) :
    ∑ k ∈ Finset.Ico K N, p k ≤ ratio * |alpha K - alpha N| := by
  have hsum : ∑ k ∈ Finset.Ico K N, |alpha k - alpha (k + 1)|
      = |alpha K - alpha N| := by
    have htele : ∑ k ∈ Finset.Ico K N, (alpha k - alpha (k + 1))
        = alpha K - alpha N := by
      rw [Finset.sum_Ico_eq_sub _ hKN, Finset.sum_range_sub' alpha N,
        Finset.sum_range_sub' alpha K]
      ring
    rcases hsign with hpos | hneg
    · rw [Finset.sum_congr rfl (fun k hk => abs_of_nonneg
        (hpos k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)), htele]
      exact (abs_of_nonneg (by
        rw [← htele]
        exact Finset.sum_nonneg (fun k hk =>
          hpos k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2))).symm
    · have : ∑ k ∈ Finset.Ico K N, |alpha k - alpha (k + 1)|
          = ∑ k ∈ Finset.Ico K N, -(alpha k - alpha (k + 1)) :=
        Finset.sum_congr rfl (fun k hk => abs_of_nonpos
          (hneg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2))
      rw [this, Finset.sum_neg_distrib, htele]
      exact (abs_of_nonpos (by
        rw [← htele]
        exact Finset.sum_nonpos (fun k hk =>
          hneg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2))).symm
  calc ∑ k ∈ Finset.Ico K N, p k
      ≤ ∑ k ∈ Finset.Ico K N, ratio * |alpha k - alpha (k + 1)| :=
        Finset.sum_le_sum (fun k hk =>
          hp k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
    _ = ratio * ∑ k ∈ Finset.Ico K N, |alpha k - alpha (k + 1)| := by
        rw [Finset.mul_sum]
    _ = ratio * |alpha K - alpha N| := by rw [hsum]

/-- (4) Finite edge split for `R_m`: with explicit per-edge bounds
`E_j` for `j < J` (the finite form of
`sup_{k>=m-J} |law_j-linf| . |g_k|`) and `r_j` for `J <= j < m`
(the finite form of `sup_k |law_j-linf| . |g_k|`),
`R_m <= sum_{j<J} E_j + sum_{J<=j<m} r_j`. -/
theorem edge_split {n : ℕ} (law : ℕ → Fin n → ℝ)
    (linf : Fin n → ℝ) (g : ℕ → Fin n → ℝ) (E r : ℕ → ℝ)
    (J m : ℕ) (hJm : J ≤ m)
    (hE : ∀ j, j < J →
      absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) ≤ E j)
    (hr : ∀ j, J ≤ j → j < m →
      absPair (fun i => |law j i - linf i|) (g (m - 1 - j)) ≤ r j) :
    (∑ j ∈ range m,
        absPair (fun i => |law j i - linf i|) (g (m - 1 - j)))
      ≤ (∑ j ∈ range J, E j) + ∑ j ∈ Finset.Ico J m, r j := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => absPair (fun i => |law j i - linf i|) (g (m - 1 - j))) hJm
  rw [← hsplit]
  exact add_le_add
    (Finset.sum_le_sum (fun j hj => hE j (Finset.mem_range.mp hj)))
    (Finset.sum_le_sum (fun j hj =>
      hr j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2))

#print axioms diagonal_split
#print axioms c_eq_alpha_sub
#print axioms alpha_tail_finite
#print axioms edge_split

end LawabsDiagonalSplit
