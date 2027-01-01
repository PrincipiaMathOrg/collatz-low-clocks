import Mathlib
import Collatz.Community.Ledger.RowQuadratic

/-!
# Summing the per-row bound: an upper estimate on `P` bounds total survival

Rows indexed by a finset `s`: row `i` starts at `z i ≤ 2^L` and stays `≥ 16` through
`m i ≥ 1` complete 64-step blocks. `P i = ∑_{j<m i} (W_ij² - 128)`.

* `rows_lower`: `∑_i (76640 m_i + 99040 - 24760 L) ≤ 1000 ∑_i P_i`.
* `survival_of_upper`: if `∑_i P_i ≤ B`, then `76640 ∑_i m_i ≤ 1000 B + 24760 L · #s`.

This is the deterministic implication "upper estimate on `P_k` ⇒ bound on the total number of
complete surviving blocks" of n-a9bd8a5d1a, with the upper estimate an explicit hypothesis.
-/

namespace CollatzConjecture.RowSum


open Finset CollatzConjecture.SignedPrefixGate

/-- The quadratic block statistic of a row. -/
def P (z m : ℕ) : ℤ :=
  ∑ j ∈ range m, (((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) ^ 2 - 128)

theorem rows_lower {ι : Type*} (s : Finset ι) (z m : ι → ℕ) (L : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (h : ∀ i ∈ s, ∀ t ≤ 64 * m i, 16 ≤ shortcutStep^[t] (z i))
    (hz : ∀ i ∈ s, z i ≤ 2 ^ L) :
    ∑ i ∈ s, ((76640 * m i + 99040 : ℤ) - 24760 * L) ≤ 1000 * ∑ i ∈ s, P (z i) (m i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => RowQuadratic.row_quadratic (hm i hi) (h i hi) (hz i hi)

theorem survival_of_upper {ι : Type*} (s : Finset ι) (z m : ι → ℕ) (L : ℕ) (B : ℤ)
    (hm : ∀ i ∈ s, 0 < m i) (h : ∀ i ∈ s, ∀ t ≤ 64 * m i, 16 ≤ shortcutStep^[t] (z i))
    (hz : ∀ i ∈ s, z i ≤ 2 ^ L) (hB : ∑ i ∈ s, P (z i) (m i) ≤ B) :
    76640 * (∑ i ∈ s, m i : ℤ) ≤ 1000 * B + 24760 * L * s.card := by
  have hl := rows_lower s z m L hm h hz
  have e : ∑ i ∈ s, ((76640 * m i + 99040 : ℤ) - 24760 * L) =
      76640 * ∑ i ∈ s, (m i : ℤ) + 99040 * s.card - 24760 * L * s.card := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [e] at hl
  have hc : (0 : ℤ) ≤ 99040 * s.card := by positivity
  linarith

end CollatzConjecture.RowSum
