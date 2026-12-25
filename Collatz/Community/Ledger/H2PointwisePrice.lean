import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# H2 pointwise price: an affordable aligned H2 donor is at most its owner

Part lean-fac28378d028 (from think-6cc45cf71554; source n-4dcf6ab669, Theorem 1(b)).

With `T = shortcutStep` and `oddCount D n` the number of odd iterates among
`D, T D, …, T^[n-1] D`:

* `pow_oddCount_mul_le`: `3 ^ oddCount D n * D ≤ 2 ^ n * T^[n] D` (each odd step at least
  multiplies by `3/2`, each even step halves).
* `donor_le_owner_lower`: if `D ≡ 2098 (mod 2304)`, `T^[n] D = 665 + 729 v` and
  `81 · 2^n ≤ 256 · 3^(oddCount D n)`, then `D ≤ 2098 + 2304 v`.
* `donor_le_owner_swapped`: if `T^[n] D = 5975 + 6561 v` and
  `729 · 2^n ≤ 256 · 3^(oddCount D n)`, then `D ≤ 2098 + 2304 v`.

In the single-ticket H2 purchase model of n-2f42180e67 (owner `O(v) = 2098 + 2304 v`) this says an
affordable aligned donor is itself an owner `O(u)` with `u ≤ v`.
-/

namespace CollatzConjecture.H2PointwisePrice

open Finset

/-- The number of odd iterates among `D, T D, …, T^[n-1] D`. -/
def oddCount (D n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => (shortcutStep^[i] D) % 2 = 1)).card

theorem oddCount_succ (D n : ℕ) :
    oddCount D (n + 1) = oddCount D n + (if shortcutStep^[n] D % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- `3 ^ oddCount D n * D ≤ 2 ^ n * T^[n] D`. -/
theorem pow_oddCount_mul_le (D n : ℕ) : 3 ^ oddCount D n * D ≤ 2 ^ n * shortcutStep^[n] D := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [oddCount_succ, Function.iterate_succ_apply', pow_succ (2 : ℕ) n, pow_add]
    set y := shortcutStep^[n] D with hy_def
    by_cases hy : y % 2 = 1
    · rw [if_pos hy, pow_one]
      have h := shortcutStep_of_mod_two_eq_one hy
      have h2 : 3 * y ≤ 2 * shortcutStep y := by rw [h]; omega
      calc 3 ^ oddCount D n * 3 * D = 3 * (3 ^ oddCount D n * D) := by ring
        _ ≤ 3 * (2 ^ n * y) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ n * (3 * y) := by ring
        _ ≤ 2 ^ n * (2 * shortcutStep y) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ n * 2 * shortcutStep y := by ring
    · rw [if_neg hy, pow_zero, mul_one]
      have h0 : y % 2 = 0 := by omega
      have h := shortcutStep_of_mod_two_eq_zero h0
      have h2 : y = 2 * shortcutStep y := by rw [h]; omega
      calc 3 ^ oddCount D n * D ≤ 2 ^ n * y := ih
        _ = 2 ^ n * 2 * shortcutStep y := by rw [mul_assoc]; exact congrArg _ h2

/-- Lower alignment: an affordable donor `D ≡ 2098 (mod 2304)` landing on `665 + 729 v` is at most
the owner `2098 + 2304 v`. -/
theorem donor_le_owner_lower (D v n : ℕ)
    (hD : D % 2304 = 2098)
    (hland : shortcutStep^[n] D = 665 + 729 * v)
    (haff : 81 * 2 ^ n ≤ 256 * 3 ^ oddCount D n) :
    D ≤ 2098 + 2304 * v := by
  have h0 := pow_oddCount_mul_le D n
  rw [hland] at h0
  have hA : 0 < 3 ^ oddCount D n := by positivity
  have key : 3 ^ oddCount D n * (81 * D) ≤ 3 ^ oddCount D n * (256 * (665 + 729 * v)) := by
    calc 3 ^ oddCount D n * (81 * D) = 81 * (3 ^ oddCount D n * D) := by ring
      _ ≤ 81 * (2 ^ n * (665 + 729 * v)) := Nat.mul_le_mul_left _ h0
      _ = (81 * 2 ^ n) * (665 + 729 * v) := by ring
      _ ≤ (256 * 3 ^ oddCount D n) * (665 + 729 * v) := Nat.mul_le_mul_right _ haff
      _ = 3 ^ oddCount D n * (256 * (665 + 729 * v)) := by ring
  have hlin : 81 * D ≤ 256 * (665 + 729 * v) := Nat.le_of_mul_le_mul_left key hA
  omega

/-- Swapped alignment: an affordable donor landing on `5975 + 6561 v` is at most the owner
`2098 + 2304 v`. -/
theorem donor_le_owner_swapped (D v n : ℕ)
    (hland : shortcutStep^[n] D = 5975 + 6561 * v)
    (haff : 729 * 2 ^ n ≤ 256 * 3 ^ oddCount D n) :
    D ≤ 2098 + 2304 * v := by
  have h0 := pow_oddCount_mul_le D n
  rw [hland] at h0
  have hA : 0 < 3 ^ oddCount D n := by positivity
  have key : 3 ^ oddCount D n * (729 * D) ≤ 3 ^ oddCount D n * (256 * (5975 + 6561 * v)) := by
    calc 3 ^ oddCount D n * (729 * D) = 729 * (3 ^ oddCount D n * D) := by ring
      _ ≤ 729 * (2 ^ n * (5975 + 6561 * v)) := Nat.mul_le_mul_left _ h0
      _ = (729 * 2 ^ n) * (5975 + 6561 * v) := by ring
      _ ≤ (256 * 3 ^ oddCount D n) * (5975 + 6561 * v) := Nat.mul_le_mul_right _ haff
      _ = 3 ^ oddCount D n * (256 * (5975 + 6561 * v)) := by ring
  have hlin : 729 * D ≤ 256 * (5975 + 6561 * v) := Nat.le_of_mul_le_mul_left key hA
  omega

end CollatzConjecture.H2PointwisePrice
