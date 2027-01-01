import Mathlib
import Collatz.Community.Ledger.CycleSumLowerBound

/-!
# Upper bound for the cycle-equation sum

With every `e_i ≥ 1`, `E_j = ∑_(i<j) e_i`, `K = E_k`: `E_j + k ≤ j + K` for `j ≤ k`, hence
`S 2^k + 2^K 2^k ≤ 2^K 3^k` where `S = ∑_(j<k) 3^(k-(j+1)) 2^(E_j)`, i.e.
`S ≤ 2^(K-k) (3^k - 2^k)`. With `OrbitCycleEquation.cycle_eq` this bounds a cycle element by
`x (2^K - 3^k) ≤ 2^(K-k) (3^k - 2^k)`.
-/

namespace CollatzConjecture.CycleSumUpperBound

open Finset

theorem partial_le {e : ℕ → ℕ} (he : ∀ i, 1 ≤ e i) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ range j, e i + k ≤ j + ∑ i ∈ range k, e i := by
  rw [← sum_range_add_sum_Ico e hjk]
  have : k - j ≤ ∑ i ∈ Ico j k, e i := by
    have := sum_le_sum (s := Ico j k) (fun i _ => he i)
    simpa using this
  omega

theorem upper {e : ℕ → ℕ} (he : ∀ i, 1 ≤ e i) (k : ℕ) :
    (∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e i)) * 2 ^ k +
        2 ^ (∑ i ∈ range k, e i) * 2 ^ k ≤
      2 ^ (∑ i ∈ range k, e i) * 3 ^ k := by
  have hterm : (∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e i)) * 2 ^ k ≤
      2 ^ (∑ i ∈ range k, e i) * ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ j := by
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    have hp : 2 ^ (∑ i ∈ range j, e i) * 2 ^ k ≤ 2 ^ (∑ i ∈ range k, e i) * 2 ^ j := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by have := partial_le he hj.le; omega)
    calc 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e i) * 2 ^ k
        = 3 ^ (k - (j + 1)) * (2 ^ (∑ i ∈ range j, e i) * 2 ^ k) := by ring
      _ ≤ 3 ^ (k - (j + 1)) * (2 ^ (∑ i ∈ range k, e i) * 2 ^ j) := Nat.mul_le_mul_left _ hp
      _ = 2 ^ (∑ i ∈ range k, e i) * (3 ^ (k - (j + 1)) * 2 ^ j) := by ring
  have hg := CollatzConjecture.CycleSumLowerBound.geom k
  have : 2 ^ (∑ i ∈ range k, e i) * (∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ j + 2 ^ k) =
      2 ^ (∑ i ∈ range k, e i) * 3 ^ k := by rw [hg]
  rw [mul_add] at this
  omega

end CollatzConjecture.CycleSumUpperBound
