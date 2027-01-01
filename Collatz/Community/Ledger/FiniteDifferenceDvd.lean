import Mathlib
import Collatz.Community.Ledger.FiniteDifferenceSize

/-!
# Divisibility passes to finite differences

If `M ∣ u n` for all `n`
then `M ∣ diff h u r i`; if `M ∣ diff h u 1 n` for all `n` then `M ∣ diff h u (r+1) i`.
Combined with `FiniteDifferenceSize.eq_zero_of_dvd`, a difference divisible by a modulus
larger than `2^r B` vanishes.
-/

namespace CollatzConjecture.FiniteDifferenceDvd

open CollatzConjecture.FiniteDifferenceSize

theorem dvd_diff {h : ℕ} {u : ℕ → ℤ} {M : ℤ} (hM : ∀ n, M ∣ u n) :
    ∀ r i, M ∣ diff h u r i := by
  intro r
  induction r with
  | zero => intro i; exact hM i
  | succ r ih => intro i; exact dvd_sub (ih _) (ih _)

theorem dvd_diff_succ {h : ℕ} {u : ℕ → ℤ} {M : ℤ} (hM : ∀ n, M ∣ diff h u 1 n) :
    ∀ r i, M ∣ diff h u (r + 1) i := by
  intro r
  induction r with
  | zero => intro i; exact hM i
  | succ r ih => intro i; exact dvd_sub (ih _) (ih _)

theorem vanish {h : ℕ} {u : ℕ → ℤ} {B M : ℤ} (hB : ∀ i, |u i| ≤ B) (hM : ∀ n, M ∣ u n)
    {r : ℕ} (hlt : 2 ^ r * B < M) : ∀ i, diff h u r i = 0 := fun i =>
  eq_zero_of_dvd hB hlt (dvd_diff hM r i)

end CollatzConjecture.FiniteDifferenceDvd
