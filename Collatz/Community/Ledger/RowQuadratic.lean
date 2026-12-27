import Mathlib
import Collatz.Community.Ledger.RowExcess

/-!
# Per-row lower bound for the quadratic block statistic

For a row as in `RowExcess` (start `z ≤ R = 2^L`, values `≥ 16` through `m ≥ 1` complete
64-step blocks), with `W_j = 2 J_j - 64`:

`row_quadratic`: `1000 ∑_{j<m} (W_j² - 128) ≥ 76640 m + 99040 - 24760 L`,

i.e. `∑_j (W_j² - 128) ≥ 76.6 m - 24.8 log₂ R`. This is the deterministic per-row lower bound
for the main target `P_k = ∑_n ∑_{j<m_n} (W_nj² - 128) ≤ C Q log k` of n-a9bd8a5d1a. That target
compares with the brief's `28 m - 24 log₂ R`, now with constant `76.6` in `m`. Proof: Cauchy–Schwarz
`(∑ W)² ≤ m ∑ W²`, `(∑ W - 10 m)² ≥ 0`, and `RowExcess.row_excess`.
-/

namespace CollatzConjecture.RowQuadratic


open Finset CollatzConjecture.SignedPrefixGate

theorem row_quadratic {z L m : ℕ} (hm : 0 < m) (h : ∀ i ≤ 64 * m, 16 ≤ shortcutStep^[i] z)
    (hz : z ≤ 2 ^ L) :
    (76640 * m + 99040 : ℤ) - 24760 * L ≤
      1000 * ∑ j ∈ range m,
        (((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) ^ 2 - 128) := by
  have hr := RowExcess.row_excess h hz
  set W : ℕ → ℤ := fun j => (2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64 with hW
  have hcs : (∑ j ∈ range m, W j) ^ 2 ≤ (m : ℤ) * ∑ j ∈ range m, W j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℤ)) W
    simpa using this
  have hsum : ∑ j ∈ range m, (W j ^ 2 - 128) = ∑ j ∈ range m, W j ^ 2 - 128 * m := by
    rw [sum_sub_distrib]; simp only [sum_const, card_range, nsmul_eq_mul]; ring
  change (15232 * m + 4952 : ℤ) - 1238 * L ≤ 1000 * ∑ j ∈ range m, W j at hr
  change (76640 * m + 99040 : ℤ) - 24760 * L ≤ 1000 * ∑ j ∈ range m, (W j ^ 2 - 128)
  rw [hsum]
  generalize ∑ j ∈ range m, W j = S at hr hcs
  generalize ∑ j ∈ range m, W j ^ 2 = Q at hcs ⊢
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 : (0 : ℤ) ≤ (m : ℤ) * (Q - 20 * S + 100 * m) := by nlinarith [sq_nonneg (S - 10 * m)]
  have h2 : (0 : ℤ) ≤ Q - 20 * S + 100 * m := (mul_nonneg_iff_of_pos_left hm').mp h1
  linarith

end CollatzConjecture.RowQuadratic
