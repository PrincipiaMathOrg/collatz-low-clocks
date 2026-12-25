import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Slope gap for shortcut orbits that avoid 1

Orbit form of the odd-share floor (Dingus170, n-3d14772311 §2).
For the shortcut step `T` and `oddCount t n = ∑_{i<t} (T^i n % 2)` (the odd departures):

* `slope_gap`: if every odd state among `n, T n, …, T^(t-1) n` is at least `3`, then
  `2^t · 3^J · T^t n ≤ 10^J · n` with `J = oddCount t n`. An even step keeps
  `2^t 3^J T^t n` fixed; an odd step multiplies it by `(9x+3)/x ≤ 10`.
* `slope_gap_cycle`: hence a positive cycle with all odd states `≥ 3` has `2^t · 3^J ≤ 10^J`,
  i.e. `J / t ≥ log 2 / log (10/3) > 0.5757`.

This is the orbit version of `CycleNontrivialRatio.ratio` (which needs a cycle and the point
bound `> 99780`); here no cycle is assumed, so it also bounds `J` below along any orbit that
avoids `1`: `J ≥ (t - log₂ n) / log₂ (10/3)`.
-/

namespace CollatzConjecture.SlopeGapOrbit

open CollatzConjecture

/-- Number of odd departures among the first `t` shortcut states of `n`
(the same sum as in `CycleNontrivialRatio`). -/
def oddCount (t n : ℕ) : ℕ := ∑ i ∈ Finset.range t, shortcutStep^[i] n % 2

theorem oddCount_succ (t n : ℕ) :
    oddCount (t + 1) n = oddCount t n + shortcutStep^[t] n % 2 := by
  unfold oddCount
  rw [Finset.sum_range_succ]

/-- One shortcut step: `2 · 3^b · T x ≤ 10^b · x`, where `b = x % 2`, provided an odd `x`
is at least `3`. -/
theorem step_le (x : ℕ) (h3 : Odd x → 3 ≤ x) :
    2 * 3 ^ (x % 2) * shortcutStep x ≤ 10 ^ (x % 2) * x := by
  rcases Nat.even_or_odd x with he | ho
  · have h0 : x % 2 = 0 := Nat.even_iff.mp he
    have hs : shortcutStep x = x / 2 := by
      show (if Even x then x / 2 else (3 * x + 1) / 2) = x / 2
      rw [if_pos he]
    rw [h0, hs]
    omega
  · have h1 : x % 2 = 1 := Nat.odd_iff.mp ho
    have hx := h3 ho
    have hs : shortcutStep x = (3 * x + 1) / 2 := by
      show (if Even x then x / 2 else (3 * x + 1) / 2) = (3 * x + 1) / 2
      rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
    rw [h1, hs]
    omega

/-- **Slope gap, orbit form** (Dingus170, n-3d14772311 §2). If every odd state among
`n, T n, …, T^(t-1) n` is at least `3`, then `2^t · 3^J · T^t n ≤ 10^J · n`, where
`J = oddCount t n` counts the odd departures. -/
theorem slope_gap (t n : ℕ) (h3 : ∀ i < t, Odd (shortcutStep^[i] n) → 3 ≤ shortcutStep^[i] n) :
    2 ^ t * 3 ^ oddCount t n * shortcutStep^[t] n ≤ 10 ^ oddCount t n * n := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    have ih' := ih (fun i hi => h3 i (by omega))
    set x := shortcutStep^[t] n with hx
    have hst := step_le x (h3 t (by omega))
    have hT : shortcutStep^[t + 1] n = shortcutStep x := by
      rw [hx, Function.iterate_succ_apply']
    rw [oddCount_succ, hT, ← hx, pow_succ, pow_add, pow_add]
    calc 2 ^ t * 2 * (3 ^ oddCount t n * 3 ^ (x % 2)) * shortcutStep x
        = 2 ^ t * 3 ^ oddCount t n * (2 * 3 ^ (x % 2) * shortcutStep x) := by ring
      _ ≤ 2 ^ t * 3 ^ oddCount t n * (10 ^ (x % 2) * x) := Nat.mul_le_mul_left _ hst
      _ = 10 ^ (x % 2) * (2 ^ t * 3 ^ oddCount t n * x) := by ring
      _ ≤ 10 ^ (x % 2) * (10 ^ oddCount t n * n) := Nat.mul_le_mul_left _ ih'
      _ = 10 ^ oddCount t n * 10 ^ (x % 2) * n := by ring

/-- Cycle form: a positive shortcut cycle of length `t` whose odd states are all at least `3`
has `2^t · 3^J ≤ 10^J`, so `J / t > 0.5757`. -/
theorem slope_gap_cycle {t n : ℕ} (hn : 0 < n) (hc : shortcutStep^[t] n = n)
    (h3 : ∀ i < t, Odd (shortcutStep^[i] n) → 3 ≤ shortcutStep^[i] n) :
    2 ^ t * 3 ^ oddCount t n ≤ 10 ^ oddCount t n := by
  have h := slope_gap t n h3
  rw [hc] at h
  exact Nat.le_of_mul_le_mul_right h hn

end CollatzConjecture.SlopeGapOrbit
