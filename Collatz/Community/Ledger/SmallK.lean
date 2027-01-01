import Mathlib
import Collatz.Community.Ledger.CycleBounds

/-!
# Positive cycles above 32 have at least six odd steps

From `CycleBounds.cycle_freq`: `3^K < 2^p ≤ (3 + 1/N)^K`. For `K ≤ 5` the least admissible `p`
(`2, 4, 5, 7, 8`) already gives `2^p > (3 + 1/32)^K`, so a positive cycle whose orbit stays
`≥ 32` has `K ≥ 6`. (For `N = 1` the trivial cycle `1 → 2 → 1` has `K = 1`, `p = 2`.)
The lower inequality used is sign-sensitive (false for `3x - 1`).
-/

namespace CollatzConjecture.SmallK


open CollatzConjecture.SignedPrefixGate

theorem aux {N p K p0 : ℕ} (hN : 32 ≤ N) (hp0 : p0 ≤ p)
    (hhi : (2 : ℝ) ^ p ≤ (3 + 1 / (N : ℝ)) ^ K) : (2 : ℝ) ^ p0 ≤ (3 + 1 / 32) ^ K := by
  have hNr : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (N : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hNr
  have h2 : (3 + 1 / (N : ℝ)) ^ K ≤ (3 + 1 / 32) ^ K :=
    pow_le_pow_left₀ (by positivity) (by linarith) K
  have h3 : (2 : ℝ) ^ p0 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp0
  linarith

theorem six_le (N : ℕ) (hN : 32 ≤ N) {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, N ≤ shortcutStep^[i] x) :
    6 ≤ oddCount p x := by
  obtain ⟨hK, hlo, hhi⟩ := CycleBounds.cycle_freq N (by omega) hp hx0 hx horb
  generalize oddCount p x = K at hK hlo hhi
  by_contra hc
  push_neg at hc
  have key : ∀ p0 : ℕ, 2 ^ (p0 - 1) ≤ 3 ^ K → 1 ≤ p0 → (2 : ℝ) ^ p0 ≤ (3 + 1 / 32) ^ K := by
    intro p0 h0 h1
    refine aux hN ?_ hhi
    by_contra h
    push_neg at h
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show p ≤ p0 - 1 by omega)
    omega
  interval_cases K
  · have := key 2 (by norm_num) (by norm_num); norm_num at this
  · have := key 4 (by norm_num) (by norm_num); norm_num at this
  · have := key 5 (by norm_num) (by norm_num); norm_num at this
  · have := key 7 (by norm_num) (by norm_num); norm_num at this
  · have := key 8 (by norm_num) (by norm_num); norm_num at this

end CollatzConjecture.SmallK
