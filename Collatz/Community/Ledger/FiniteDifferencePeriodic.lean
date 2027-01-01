import Mathlib
import Collatz.Community.Ledger.FiniteDifferenceSize

/-!
# Finite differences, periodicity and shifts

For `FiniteDifferenceSize.diff`: differences commute with shifts
(`diff h u r (i + k) = diff h (fun n => u (n + k)) r i`), vanish for `r ≥ 1` when `u` is
`h`-periodic, and a first difference that vanishes everywhere makes `u` `h`-periodic
(the cycle-count sequences `u_i` of n-5f80078fa9 §3 are periodic with the cycle length).
-/

namespace CollatzConjecture.FiniteDifferencePeriodic

open CollatzConjecture.FiniteDifferenceSize

theorem diff_shift (h : ℕ) (u : ℕ → ℤ) (k : ℕ) :
    ∀ r i, diff h u r (i + k) = diff h (fun n => u (n + k)) r i := by
  intro r
  induction r with
  | zero => intro i; simp [diff]
  | succ r ih =>
    intro i
    simp only [diff]
    rw [← ih, ← ih, show i + h + k = i + k + h by ring]

theorem diff_periodic {h : ℕ} {u : ℕ → ℤ} (hp : ∀ i, u (i + h) = u i) :
    ∀ r i, diff h u (r + 1) i = 0 := by
  have h1 : ∀ r i, diff h u r (i + h) = diff h u r i := by
    intro r
    induction r with
    | zero => intro i; simp [diff, hp]
    | succ r ih => intro i; simp only [diff]; rw [ih, ih]
  intro r i
  simp only [diff]
  rw [h1, sub_self]

theorem periodic_of_diff_one {h : ℕ} {u : ℕ → ℤ} (hd : ∀ i, diff h u 1 i = 0) :
    ∀ i, u (i + h) = u i := by
  intro i
  have := hd i
  simp only [diff] at this
  linarith

end CollatzConjecture.FiniteDifferencePeriodic
