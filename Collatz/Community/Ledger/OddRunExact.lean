import Mathlib
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# One odd run of the shortcut map, exactly (the (U′) integer steps of n-8b5095fe8f)

`T = shortcutStep`. A run start of a `k`-run is `a = 2^k h - 1` with `h` odd.
* `run_iter`: `T^k (2^k h - 1) = 3^k h - 1` for every `h ≥ 1` (all `k` steps odd).
* `run_peak_even`: for odd `h` the peak `3^k h - 1` is even, so the run ends.
* `next_start_bound`: `2^k · (2 · T^{k+1} a) < 3^k (a + 1)`, i.e. `2a' < (a+1)(3/2)^k` for every later
  value `a'` reached by halvings (`halvings_le`).
-/

namespace CollatzConjecture.OddRunExact

open Function

theorem run_iter : ∀ (k h : ℕ), 0 < h → shortcutStep^[k] (2 ^ k * h - 1) = 3 ^ k * h - 1
  | 0, h, _ => by simp
  | k + 1, h, hh => by
    have hp : 0 < 2 ^ k * h := Nat.mul_pos (by positivity) hh
    have e2 : 2 ^ (k + 1) * h = 2 * (2 ^ k * h) := by ring
    have e3 : 2 ^ k * (3 * h) = 3 * (2 ^ k * h) := by ring
    have hodd : (2 ^ (k + 1) * h - 1) % 2 = 1 := by
      rw [e2]; generalize 2 ^ k * h = B at hp; omega
    rw [iterate_succ_apply, TenHalvingMerger.step_of_odd hodd]
    have e : (3 * (2 ^ (k + 1) * h - 1) + 1) / 2 = 2 ^ k * (3 * h) - 1 := by
      rw [e2, e3]; generalize 2 ^ k * h = B at hp; omega
    rw [e, run_iter k (3 * h) (by omega)]
    rw [pow_succ]; ring_nf

theorem run_peak_even (k h : ℕ) (hh : h % 2 = 1) : (3 ^ k * h - 1) % 2 = 0 := by
  have : (3 ^ k * h) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hh]
  have hp : 0 < 3 ^ k * h := Nat.mul_pos (by positivity) (by omega)
  omega

/-- The value after the first halving: `2 · T^{k+1}(2^k h - 1) = 3^k h - 1` for `h` odd. -/
theorem after_peak (k h : ℕ) (hh : h % 2 = 1) :
    2 * shortcutStep^[k + 1] (2 ^ k * h - 1) = 3 ^ k * h - 1 := by
  rw [iterate_succ_apply', run_iter k h (by omega),
    TenHalvingMerger.step_of_even (run_peak_even k h hh)]
  have := run_peak_even k h hh
  omega

/-- **Next run start bound.** With `a = 2^k h - 1`, `h` odd: `2^k · (2 T^{k+1} a) < 3^k (a+1)`. -/
theorem next_start_bound (k h : ℕ) (hh : h % 2 = 1) :
    2 ^ k * (2 * shortcutStep^[k + 1] (2 ^ k * h - 1)) < 3 ^ k * (2 ^ k * h - 1 + 1) := by
  rw [after_peak k h hh]
  have hp : 0 < 2 ^ k * h := Nat.mul_pos (by positivity) (by omega)
  have h3 : 0 < 3 ^ k * h := Nat.mul_pos (by positivity) (by omega)
  rw [Nat.sub_add_cancel hp]
  have e : 3 ^ k * (2 ^ k * h) = 2 ^ k * (3 ^ k * h) := by ring
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

/-- Run start size: `a + 1 = 2^k h ≥ 2^k`. -/
theorem start_ge (k h : ℕ) (hh : 0 < h) : 2 ^ k ≤ 2 ^ k * h - 1 + 1 := by
  have : 0 < 2 ^ k * h := Nat.mul_pos (by positivity) hh
  rw [Nat.sub_add_cancel this]; exact Nat.le_mul_of_pos_right _ hh

/-- Halvings of even values only decrease: `T x ≤ x` when `x` is even. -/
theorem halvings_le {x : ℕ} (hx : x % 2 = 0) : shortcutStep x ≤ x := by
  rw [TenHalvingMerger.step_of_even hx]; exact Nat.div_le_self _ _

end CollatzConjecture.OddRunExact
