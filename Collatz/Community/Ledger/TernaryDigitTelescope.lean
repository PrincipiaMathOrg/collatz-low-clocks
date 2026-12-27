import Mathlib

/-!
# Base-3 digit-sum telescoping identity along shortcut Collatz orbits

`s₃ n` is the sum of the base-3 digits of `n`, `T` the shortcut map. One step gives
`s₃ (2 T y) = s₃ y + [y odd]` (because `2 T y = 3y+1` for odd `y`, `= y` for even `y`, and
appending the digit `1` adds one). Telescoping over `k` steps:
`∑_{j<k} (s₃ (2 T^{j+1} x) - s₃ (T^{j+1} x)) = m + s₃ x - s₃ (T^k x)`,
where `m` is the number of odd steps. On a cycle the sum equals `m`.
-/

namespace CollatzConjecture.TernaryDigitTelescope

open Finset

def s3 (n : ℕ) : ℕ := (Nat.digits 3 n).sum

def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def shortcutStep (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem s3_three_mul_add_one (n : ℕ) : s3 (3 * n + 1) = s3 n + 1 := by
  unfold s3
  have h : Nat.digits 3 (3 * n + 1) = 1 :: Nat.digits 3 n := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    congr 1
    · omega
    · congr 1; omega
  rw [h, List.sum_cons]; ring

theorem s3_two_mul_step (y : ℕ) :
    s3 (2 * shortcutStep y) = s3 y + if y % 2 = 1 then 1 else 0 := by
  unfold shortcutStep
  split_ifs with h
  · rw [show 2 * ((3 * y + 1) / 2) = 3 * y + 1 by omega, s3_three_mul_add_one]
  · rw [show 2 * (y / 2) = y by omega]; simp

theorem telescope (x k : ℕ) :
    ∑ j ∈ range k, ((s3 (2 * shortcutStep^[j + 1] x) : ℤ) - s3 (shortcutStep^[j + 1] x)) =
      (((range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).card : ℤ) + s3 x
        - s3 (shortcutStep^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Finset.range_add_one, filter_insert]
    have hstep : shortcutStep^[k + 1] x = shortcutStep (shortcutStep^[k] x) :=
      Function.iterate_succ_apply' _ _ _
    have h2 := s3_two_mul_step (shortcutStep^[k + 1] x)
    have hnot : k ∉ (range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1) := by simp
    have hk := s3_two_mul_step (shortcutStep^[k] x)
    rw [← hstep] at hk
    split_ifs at hk ⊢ with h
    · rw [card_insert_of_notMem hnot]; push_cast; omega
    · push_cast; omega

theorem telescope_cycle (x k : ℕ) (hc : shortcutStep^[k] x = x) :
    ∑ j ∈ range k, ((s3 (2 * shortcutStep^[j + 1] x) : ℤ) - s3 (shortcutStep^[j + 1] x)) =
      (((range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).card : ℤ) := by
  rw [telescope, hc]; ring

/-- Non-vacuity: the trivial cycle `1 → 2 → 1` (k = 2, one odd step). -/
example : shortcutStep^[2] 1 = 1 ∧
    ((range 2).filter (fun j => (shortcutStep^[j] 1) % 2 = 1)).card = 1 := by
  decide

end CollatzConjecture.TernaryDigitTelescope
