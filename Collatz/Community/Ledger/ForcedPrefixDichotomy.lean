import Collatz.Community.Ledger.MersenneAscentE
import Collatz.Ledger.OddMergerObstruction

/-!
# Forced-prefix dichotomy for record progressions (n-ebbb41db19, items (1)–(2))

On the progression `r + 2^k·t` the first `k` shortcut steps follow one parity word:
* `iterate_block`: `T^k(r + 2^k t) = T^k r + 3^{o_k(r)}·t`, `o_k = shortcutOddCount k`;
* `oddCount_block`, `parity_block`: the odd count and every parity of the first `k` steps
  depend only on `r` (word realisation is unique mod `2^k`).

Failing prefix: if `3^{o_k(r)} < 2^k` then
* `block_descent`: `T^k(r+2^k t) < r+2^k t` as soon as `T^k r < r + (2^k − 3^{o_k(r)})·t`;
* `block_descent_eventually`: in particular for every `t > T^k r`;
* `not_mem_E`: such points are not in `MersenneAscentE.E` (for `k ≥ 1`);
* `record_not_mem_E`: for a record `n_t = n₀ + ns·t` with `ns = 2^a·o`, `o ≥ 1`, any failing
  prefix `j ≤ a` of the forced word of `n₀` puts every `n_t` with `t > T^j n₀` outside `E`.
-/

namespace CollatzConjecture.ForcedPrefixDichotomy

open CollatzConjecture

theorem iterate_block (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) = shortcutStep^[k] r + 3 ^ shortcutOddCount k r * t := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]

theorem oddCount_block (k r t : ℕ) :
    shortcutOddCount k (r + 2 ^ k * t) = shortcutOddCount k r := by
  have h := shortcutSlope_add_pow k r t
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

theorem parity_block (k r t i : ℕ) (hi : i < k) :
    (Even (shortcutStep^[i] (r + 2 ^ k * t)) ↔ Even (shortcutStep^[i] r)) := by
  have hp : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hp, show 2 ^ i * (2 * 2 ^ (k - i - 1)) * t = 2 ^ i * (2 * (2 ^ (k - i - 1) * t)) by ring,
    shortcutIterate_add_pow]
  have : Even (shortcutSlope i r * (2 * (2 ^ (k - i - 1) * t))) := (even_two_mul _).mul_left _
  rw [Nat.even_add]
  tauto

theorem block_descent (k r t : ℕ) (h : 3 ^ shortcutOddCount k r < 2 ^ k)
    (ht : shortcutStep^[k] r < r + (2 ^ k - 3 ^ shortcutOddCount k r) * t) :
    shortcutStep^[k] (r + 2 ^ k * t) < r + 2 ^ k * t := by
  rw [iterate_block]
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt h
  rw [hD] at ht ⊢
  rw [show 3 ^ shortcutOddCount k r + D + 1 - 3 ^ shortcutOddCount k r = D + 1 by omega] at ht
  generalize 3 ^ shortcutOddCount k r = P at ht ⊢
  generalize shortcutStep^[k] r = A at ht ⊢
  have e : (P + D + 1) * t = P * t + (D + 1) * t := by ring
  rw [e]
  generalize P * t = X
  generalize (D + 1) * t = Y at ht ⊢
  omega

theorem block_descent_eventually (k r t : ℕ) (h : 3 ^ shortcutOddCount k r < 2 ^ k)
    (ht : shortcutStep^[k] r < t) : shortcutStep^[k] (r + 2 ^ k * t) < r + 2 ^ k * t := by
  apply block_descent k r t h
  have h1 : 1 ≤ 2 ^ k - 3 ^ shortcutOddCount k r := by omega
  have h2 : t ≤ (2 ^ k - 3 ^ shortcutOddCount k r) * t := Nat.le_mul_of_pos_left t h1
  generalize (2 ^ k - 3 ^ shortcutOddCount k r) * t = M at h2 ⊢
  omega

theorem not_mem_E (k r t : ℕ) (hk : 1 ≤ k) (h : 3 ^ shortcutOddCount k r < 2 ^ k)
    (ht : shortcutStep^[k] r < t) : r + 2 ^ k * t ∉ MersenneAscentE.E := by
  rintro ⟨_, hE⟩
  have ht1 : 1 ≤ t := by omega
  have hsz : k ≤ Nat.size (r + 2 ^ k * t) := by
    by_contra hc
    have h1 := Nat.size_le.mp (show Nat.size (r + 2 ^ k * t) ≤ k - 1 by omega)
    have h2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ k ≤ 2 ^ k * t := Nat.le_mul_of_pos_right _ ht1
    generalize 2 ^ k * t = M at h1 h3
    omega
  exact absurd (hE k hk hsz) (not_le.mpr (block_descent_eventually k r t h ht))

theorem record_not_mem_E (n0 ns a o j t : ℕ) (hns : ns = 2 ^ a * o) (ho : 1 ≤ o)
    (hj1 : 1 ≤ j) (hja : j ≤ a) (h : 3 ^ shortcutOddCount j n0 < 2 ^ j)
    (ht : shortcutStep^[j] n0 < t) : n0 + ns * t ∉ MersenneAscentE.E := by
  have hp : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by rw [← pow_add, Nat.add_sub_cancel' hja]
  have e : n0 + ns * t = n0 + 2 ^ j * (2 ^ (a - j) * o * t) := by
    rw [hns, hp]; ring
  rw [e]
  have hm : t ≤ 2 ^ (a - j) * o * t := Nat.le_mul_of_pos_left t (Nat.mul_pos (by positivity) ho)
  exact not_mem_E j n0 _ hj1 h (lt_of_lt_of_le ht hm)

end CollatzConjecture.ForcedPrefixDichotomy
