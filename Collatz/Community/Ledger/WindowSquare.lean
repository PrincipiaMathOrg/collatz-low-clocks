import Mathlib
import Collatz.Community.Ledger.TerrasDropCount

/-!
# Second moment of the signed parity excess on complete windows

`sq_binom m`: `∑_{i ≤ m} C(m,i) (2i - m)² = m 2^m`.

`window_sq ℓ x y u` (`y` odd): over any window of `2^ℓ` consecutive `t`,
`∑_t (2 J_ℓ(x + y t) - ℓ)² = ℓ 2^ℓ`, with `J_ℓ = oddCount ℓ`.
For `ℓ = 64`: on every complete residue system mod `2^64` along an odd-slope progression the
block statistic `W = 2J - 64` of n-a9bd8a5d1a has mean square exactly `64`, half of the `128`
subtracted in `P_k = ∑ (W² - 128)`. So complete windows contribute `-64` per block to `P_k`; the
open upper estimate concerns only the deviation of the actually visited residues from complete
windows (the brief's "signed cancellation on actual visited residues mod 2^64").
-/

namespace CollatzConjecture.WindowSquare


open Finset CollatzConjecture.SignedPrefixGate

theorem sq_binom (m : ℕ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℤ) * (2 * i - m) ^ 2 = (m : ℤ) * 2 ^ m := by
  rcases m with _ | n
  · simp
  · have h0 := Nat.sum_range_choose (n + 1)
    have h1 := Nat.sum_range_choose n
    have h2 := Nat.sum_range_mul_choose n
    have h3 := Nat.sum_range_mul_choose (n + 1)
    simp only [Nat.add_sub_cancel] at h3
    have h4 : ∑ i ∈ range (n + 1 + 1), i ^ 2 * (n + 1).choose i =
        (n + 1) * ∑ i ∈ range (n + 1), (i * n.choose i + n.choose i) := by
      rw [sum_range_succ', zero_pow two_ne_zero, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := Nat.add_one_mul_choose_eq n i
      calc (i + 1) ^ 2 * (n + 1).choose (i + 1)
          = (i + 1) * ((n + 1).choose (i + 1) * (i + 1)) := by ring
        _ = (i + 1) * ((n + 1) * n.choose i) := by rw [hc]
        _ = (n + 1) * (i * n.choose i + n.choose i) := by ring
    rw [sum_add_distrib, h1] at h4
    have h2' : 2 * ∑ i ∈ range (n + 1), i * n.choose i = n * 2 ^ n := by
      rw [h2]
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have Z0 : ∑ i ∈ range (n + 1 + 1), ((n + 1).choose i : ℤ) = 2 ^ (n + 1) := by
      exact_mod_cast h0
    have Z3 : ∑ i ∈ range (n + 1 + 1), (i : ℤ) * (n + 1).choose i = (n + 1) * 2 ^ n := by
      exact_mod_cast h3
    have Z4 : ∑ i ∈ range (n + 1 + 1), (i : ℤ) ^ 2 * (n + 1).choose i =
        (n + 1) * ((∑ i ∈ range (n + 1), i * n.choose i : ℕ) + 2 ^ n) := by
      exact_mod_cast h4
    have Z2 : 2 * ((∑ i ∈ range (n + 1), i * n.choose i : ℕ) : ℤ) = n * 2 ^ n := by
      exact_mod_cast h2'
    have e : ∑ i ∈ range (n + 1 + 1), ((n + 1).choose i : ℤ) * (2 * i - (n + 1 : ℕ)) ^ 2 =
        4 * ∑ i ∈ range (n + 1 + 1), (i : ℤ) ^ 2 * (n + 1).choose i
          - 4 * (n + 1) * ∑ i ∈ range (n + 1 + 1), (i : ℤ) * (n + 1).choose i
          + (n + 1) ^ 2 * ∑ i ∈ range (n + 1 + 1), ((n + 1).choose i : ℤ) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [e, Z0, Z3, Z4]
    generalize (∑ i ∈ range (n + 1), i * n.choose i) = S at Z2 ⊢
    push_cast
    linear_combination (2 * ((n : ℤ) + 1)) * Z2

theorem window_sq (ℓ x y u : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ Ico u (u + 2 ^ ℓ), ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ) ^ 2 = ℓ * 2 ^ ℓ := by
  rw [← sum_fiberwise_of_maps_to (g := fun t => oddCount ℓ (x + y * t)) (t := range (ℓ + 1))
    (by intro t _; exact mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ℓ _)))
    (fun t => ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ) ^ 2)]
  rw [← sq_binom ℓ]
  refine sum_congr rfl fun a _ => ?_
  have hc : ∀ t ∈ (Ico u (u + 2 ^ ℓ)).filter (fun t => oddCount ℓ (x + y * t) = a),
      ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ) ^ 2 = ((2 : ℤ) * a - ℓ) ^ 2 :=
    fun t ht => by rw [(mem_filter.mp ht).2]
  rw [sum_congr rfl hc, sum_const, AffineOddCount.exact_count_window ℓ x y u a hy, nsmul_eq_mul]

end CollatzConjecture.WindowSquare
