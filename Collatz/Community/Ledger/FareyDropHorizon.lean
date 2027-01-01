import Mathlib
import Collatz.Community.Ledger.FareyPairTable
import Collatz.Community.Ledger.CycleProductBound
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Below the Farey horizon a contracting parity coefficient forces a drop

For a start `n ≥ m` and a Farey pair `FareyPair m p q p' q'` (`FareyPairTable`): if the parity
coefficient of the first `h < p + p'` shortcut steps contracts, `shortcutSlope h n < 2^h`
(that is `3^o < 2^h` with `o` odd steps), then the orbit itself falls below `n` within `h` steps
(`drop_of_pair`). So for `n ≥ m` the stopping time and the coefficient stopping time agree up to
the horizon `p + p'`.

Proof: if `T^i n ≥ n ≥ m` for all `i ≤ h`, the product bound along the path (`path_le`) gives
`2^h m^o ≤ (3m+1)^o`, which the Farey pair excludes for `o < q + q'`, while `o ≥ q + q'` needs
`h ≥ p + p'`.

`drop_two_pow_68` is the instance `m = 2^68`, horizon `114208327604`. It needs no cycle and no
verification hypothesis, and extends `Row314FirstDropHorizon.drop` (same horizon, starts
`n ≥ 2^71`) to `n ≥ 2^68` and to every level of the table. -/

namespace CollatzConjecture.FareyDropHorizon

open CollatzConjecture Finset FareyPairTable

/-- The product bound along a path whose first `h` points are `≥ m`. -/
theorem path_le (m n : ℕ) : ∀ h, (∀ i < h, m ≤ shortcutStep^[i] n) →
    2 ^ h * shortcutStep^[h] n * m ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) ≤
      (3 * m + 1) ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) * n
  | 0, _ => by simp
  | h + 1, hm => by
    have ih := path_le m n h fun i hi => hm i (by omega)
    have hs := CycleProductBound.step_le (shortcutStep^[h] n) m (hm h (by omega))
    rw [← Function.iterate_succ_apply' shortcutStep h n] at hs
    simp only [sum_range_succ, pow_succ, pow_add]
    calc 2 ^ h * 2 * shortcutStep^[h + 1] n *
          (m ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) * m ^ (shortcutStep^[h] n % 2))
        = 2 ^ h * m ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) *
          (2 * shortcutStep^[h + 1] n * m ^ (shortcutStep^[h] n % 2)) := by ring
      _ ≤ 2 ^ h * m ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) *
          ((3 * m + 1) ^ (shortcutStep^[h] n % 2) * shortcutStep^[h] n) :=
        Nat.mul_le_mul_left _ hs
      _ = (3 * m + 1) ^ (shortcutStep^[h] n % 2) *
          (2 ^ h * shortcutStep^[h] n * m ^ (∑ i ∈ range h, shortcutStep^[i] n % 2)) := by ring
      _ ≤ (3 * m + 1) ^ (shortcutStep^[h] n % 2) *
          ((3 * m + 1) ^ (∑ i ∈ range h, shortcutStep^[i] n % 2) * n) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

variable {m p q p' q' : ℕ}

/-- **Drop below the horizon.** For `n ≥ m`, a contracting parity coefficient at a time
`h < p + p'` forces `T^i n < n` for some `i ≤ h`. -/
theorem drop_of_pair (hp : FareyPair m p q p' q') (hm1 : 1 ≤ m) {n h : ℕ} (hn : m ≤ n)
    (hh : h < p + p') (cross : shortcutSlope h n < 2 ^ h) :
    ∃ i ≤ h, shortcutStep^[i] n < n := by
  by_contra hno
  push Not at hno
  have hpath := path_le m n h fun i hi => hn.trans (hno i hi.le)
  rw [ParityVectorBijection.slope_eq_three_pow_sum] at cross
  generalize ∑ i ∈ range h, shortcutStep^[i] n % 2 = o at hpath cross
  have hprod : 2 ^ h * m ^ o ≤ (3 * m + 1) ^ o := by
    have h1 : 2 ^ h * n * m ^ o ≤ 2 ^ h * shortcutStep^[h] n * m ^ o :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hno h le_rfl))
    have h2 : 2 ^ h * m ^ o * n ≤ (3 * m + 1) ^ o * n := by
      calc 2 ^ h * m ^ o * n = 2 ^ h * n * m ^ o := by ring
        _ ≤ _ := h1.trans hpath
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  rcases Nat.lt_or_ge o (q + q') with ho | ho
  · rcases Nat.eq_zero_or_pos o with rfl | ho0
    · rw [pow_zero] at cross
      rw [pow_zero, pow_zero, mul_one] at hprod
      omega
    · exact absurd hprod (not_le.2 (hp.excludes ho0 ho cross))
  · have := hp.period_ge ho cross
    omega

/-- The first contracting time below the horizon is the stopping time: no earlier drop, and a
drop exactly then. -/
theorem first_drop_of_pair (hp : FareyPair m p q p' q') (hm1 : 1 ≤ m) {n h : ℕ} (hn : m ≤ n)
    (hh : h < p + p') (cross : shortcutSlope h n < 2 ^ h)
    (prior : ∀ j < h, n ≤ shortcutStep^[j] n) : shortcutStep^[h] n < n := by
  obtain ⟨i, hi, hlt⟩ := drop_of_pair hp hm1 hn hh cross
  rcases Nat.lt_or_ge i h with h' | h'
  · exact absurd hlt (not_lt.2 (prior i h'))
  · have : i = h := by omega
    exact this ▸ hlt

/-- For `n ≥ 2^68`, a contracting parity coefficient before step `114208327604` forces a
drop. -/
theorem drop_two_pow_68 {n h : ℕ} (hn : 2 ^ 68 ≤ n) (hh : h < 114208327604)
    (cross : shortcutSlope h n < 2 ^ h) : ∃ i ≤ h, shortcutStep^[i] n < n :=
  drop_of_pair pair68 Nat.one_le_two_pow hn (by omega) cross

end CollatzConjecture.FareyDropHorizon
