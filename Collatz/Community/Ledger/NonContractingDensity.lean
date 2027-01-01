import Collatz.Community.Ledger.ParityWordCount

/-!
# Exponential decay of non-contracting parity words (Terras–Everett, explicit rate)

Write `odd m n` for the number of odd steps among the first `m` shortcut steps of `n`.
The affine coefficient of `T^[m]` is `3^(odd m n) / 2^m`; the orbit has not contracted
by step `m` (in coefficient) exactly when `2^m ≤ 3^(odd m n)`.

* `card_noncontract_words`: `#{w : Fin m → Bool | 2^m ≤ 3^(ones w)} * 2^⌈5m/8⌉ ≤ 3^m`.
* `card_noncontract`: on every full period, `#{n < 2^m N | 2^m ≤ 3^(odd m n)} * 2^⌈5m/8⌉ ≤ N * 3^m`.

Since `3 / 2^(13/8) < 0.973`, the share of non-contracting starts in `[0, 2^m N)` is at
most `0.973^m`. Every start whose coefficient stopping time exceeds `m` is non-contracting
at step `m`, so the same bound holds for them.  The key inequality is `3^5 = 243 < 256 = 2^8`,
which gives `8·(odd m n) ≥ 5m` on the non-contracting set.
-/

namespace CollatzConjecture.NonContractingDensity

open Finset CollatzConjecture.ParityWordCount

/-- Number of `true` letters of a word. -/
def ones {m : ℕ} (w : Fin m → Bool) : ℕ := (univ.filter (fun i => w i = true)).card

/-- `∑_w 2^(ones w) = 3^m`. -/
theorem sum_two_pow_ones (m : ℕ) : ∑ w : Fin m → Bool, 2 ^ ones w = 3 ^ m := by
  have h : ∀ w : Fin m → Bool, 2 ^ ones w = ∏ i, (if w i = true then 2 else 1) := by
    intro w
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = true then 2 else 1)]
  simp

/-- `243 < 256`: a non-contracting word has at least `5/8` odd letters. -/
theorem five_eighths {m j : ℕ} (h : 2 ^ m ≤ 3 ^ j) : (5 * m + 7) / 8 ≤ j := by
  by_contra hc
  have hj : 8 * j + 1 ≤ 5 * m := by omega
  have h8 : 2 ^ (8 * m) ≤ 3 ^ (8 * j) := by
    rw [pow_mul', pow_mul']; exact Nat.pow_le_pow_left h 8
  have h1 : 3 ^ (8 * j) < 3 ^ (5 * m) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 3 ^ (5 * m) ≤ 2 ^ (8 * m) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) m
  omega

theorem card_noncontract_words (m : ℕ) :
    (univ.filter (fun w : Fin m → Bool => 2 ^ m ≤ 3 ^ ones w)).card * 2 ^ ((5 * m + 7) / 8)
      ≤ 3 ^ m := by
  rw [← sum_two_pow_ones m, card_eq_sum_ones, sum_mul]
  calc ∑ w ∈ univ.filter (fun w : Fin m → Bool => 2 ^ m ≤ 3 ^ ones w), 1 * 2 ^ ((5 * m + 7) / 8)
      ≤ ∑ w ∈ univ.filter (fun w : Fin m → Bool => 2 ^ m ≤ 3 ^ ones w), 2 ^ ones w := by
        apply sum_le_sum
        intro w hw
        simp only [mem_filter] at hw
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (five_eighths hw.2)
    _ ≤ ∑ w : Fin m → Bool, 2 ^ ones w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- Odd steps among the first `m` shortcut steps of `n`. -/
def odd (m n : ℕ) : ℕ := ones (word m n)

/-- Terras–Everett with an explicit rate: on any union of `N` full periods mod `2^m`,
at most `N * 3^m / 2^⌈5m/8⌉` starts are non-contracting at step `m`
(a share below `0.973^m`). -/
theorem card_noncontract (m N : ℕ) :
    ((range (2 ^ m * N)).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card * 2 ^ ((5 * m + 7) / 8)
      ≤ N * 3 ^ m := by
  have := card_filter_range_mul m N (fun w => 2 ^ m ≤ 3 ^ ones w)
  have h2 := Nat.mul_le_mul_left N (card_noncontract_words m)
  rw [← mul_assoc, ← this] at h2
  exact h2

/-- Non-vacuity: among `n < 2^8`, at most `3^8 / 2^5 = 205` are non-contracting at step 8;
the exact count is `37`. -/
example : ((range (2 ^ 8 * 1)).filter (fun n => 2 ^ 8 ≤ 3 ^ odd 8 n)).card = 37 := by
  decide +kernel

end CollatzConjecture.NonContractingDensity
