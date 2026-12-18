import Mathlib
import Collatz.Community.Ledger.TerrasStuckCount

/-! # Exponential decay of the stopping-time tail (Terras 1976)

`bad_le`: `#bad_k · 25^k ≤ 49^k`, from `TerrasBadCount.bad_count`
(`#bad_k^8 · 1944^k ≤ 390625^k`) and `390625 · 25^8 ≤ 1944 · 49^8`.

`stuck_le`: once `N` is large (explicitly in `k`), at most
`((49/50)^k + 2 (1/2)^k) N` starts `n < N` satisfy `n ≤ T^k n`. So the proportion of starts
that have not descended by step `k` decays exponentially in `k`, uniformly in large `N`. -/

namespace CollatzConjecture.TerrasDecay



open CollatzConjecture Finset TerrasStuckCount

theorem bad_le (k : ℕ) : (bad k).card * 25 ^ k ≤ 49 ^ k := by
  by_contra h
  push_neg at h
  have h8 := pow_lt_pow_left₀ h (by positivity) (by norm_num : (8 : ℕ) ≠ 0)
  have hb : (bad k).card ^ 8 * 1944 ^ k ≤ 390625 ^ k := TerrasBadCount.bad_count k
  have hc : (390625 * 25 ^ 8) ^ k ≤ (1944 * 49 ^ 8) ^ k :=
    Nat.pow_le_pow_left (by norm_num) k
  rw [mul_pow, mul_pow] at hc
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 8, pow_mul, pow_mul] at h8
  have := Nat.mul_lt_mul_of_pos_right h8 (by positivity : 0 < 1944 ^ k)
  have := Nat.mul_le_mul_right ((25 ^ 8) ^ k) hb
  linarith

/-- For `N ≥ 49^k 2^k + 25^k 2^k + 50^k ∑_{r<2^k} T^k r`, the starts `n < N` with
`n ≤ T^k n` number at most `(49^k + 2·25^k) N / 50^k`. -/
theorem stuck_le (k N : ℕ)
    (hN : 49 ^ k * 2 ^ k + 25 ^ k * 2 ^ k + (∑ r ∈ range (2 ^ k), shortcutStep^[k] r) * 50 ^ k ≤ N) :
    ((range N).filter fun n => n ≤ shortcutStep^[k] n).card * 50 ^ k ≤ (49 ^ k + 2 * 25 ^ k) * N := by
  have h1 := stuck_count k N
  have h3 := bad_le k
  have h2 : 2 ^ k * (N / 2 ^ k) ≤ N := Nat.mul_div_le N (2 ^ k)
  have h50 : (50 : ℕ) ^ k = 25 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hd : 1 ≤ 25 ^ k := Nat.one_le_pow _ _ (by norm_num)
  set c := ((range N).filter fun n => n ≤ shortcutStep^[k] n).card
  set b := (bad k).card
  set C := ∑ r ∈ range (2 ^ k), shortcutStep^[k] r
  set q := N / 2 ^ k
  set a := 49 ^ k
  set d := 25 ^ k
  set e := 2 ^ k
  rw [h50] at hN ⊢
  calc c * (d * e) ≤ ((b + 1) * (q + 1) + C) * (d * e) := Nat.mul_le_mul_right _ h1
    _ = (b * d + d) * (e * q + e) + C * (d * e) := by ring
    _ ≤ (a + d) * (N + e) + C * (d * e) := by gcongr <;> omega
    _ = (a + d) * N + (a * e + d * e + C * (d * e)) := by ring
    _ ≤ (a + d) * N + d * N := by nlinarith
    _ = (a + 2 * d) * N := by ring

end CollatzConjecture.TerrasDecay
