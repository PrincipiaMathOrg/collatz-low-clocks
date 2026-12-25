import Mathlib
import Collatz.Community.Ledger.LevelGcdShiftCount
import Collatz.Community.Ledger.LevelUnconditional
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# Unconditional peak bound and `gcd(S, K) > 1` switch count for `L`-level cycles

@antoKeinanen's `LevelGcdShiftCount` (part lean-e1de9ed3b39b, paper n-dd7be756f8 §3) proves, under
the one-sided measure `c / K^μ ≤ S log 2 - K log 3` and with no coprimality:

* `lt_three_pow_of_gap`: every state of an `L`-level cycle is `< 3^⌈log₃ (2^L K^(1+μ) / (3c))⌉`;
* `gcd_shift_switch_count`: for `gcd(S, K) > 1`, `K ≤ #{level-offset changes} · ⌈…⌉`.

A cycle has `3^K < 2^S` (`TwoLevelUncond.three_lt_two`), and Erichou's Theorem 1
(`LevelUnconditional.measure_at`) then gives the measure with `c = 2/3^61`, `μ = 61`. So:

* `peak_unconditional`: every state of every `L`-level cycle (any `gcd(S, K)`) is
  `< 3^⌈log₃ (2^L K^62 / (3 · 2/3^61))⌉`, i.e. `≤ 3 · 3^60 · 2^L K^62 / 2`, polynomial in `K`.
* `gcd_switch_unconditional`: the `gcd(S, K) > 1` count with no hypothesis.

With `LevelUnconditional.level_switch_unconditional` (coprime case) this bounds `K` by the number
of level changes for every `L`-level cycle, with no outside input.

This does **not** prove `noNontrivialCycle`: cycles with many level changes remain.
-/

namespace CollatzConjecture.LevelUnconditionalAnyGcd

set_option maxRecDepth 20000

/-- **Peak bound, unconditional**: every state of an `L`-level cycle is below
`3^⌈log₃ (2^L K^62 / (3 · 2/3^61))⌉`; no coprimality, no measure hypothesis. -/
theorem peak_unconditional {K S L : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ i, x i < 3 ^ ⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (61 : ℝ)) / (3 * (2 / 3 ^ 61)))⌉₊ := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  exact LevelGcdShiftCount.lt_three_pow_of_gap (c := (2 / 3 ^ 61 : ℝ)) (μ := (61 : ℝ)) hK hx hodd
    hstep hh hhp he (by norm_num) (LevelUnconditional.measure_at hK h32)

/-- **`gcd(S, K) > 1` switch count, unconditional.** -/
theorem gcd_switch_unconditional {K S L : ℕ} (hK : 2 ≤ K) (hg : 1 < Nat.gcd S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    (K : ℝ) ≤ (((Finset.range K).filter (fun n =>
        h (n + K / Nat.gcd S K) + h (n + 1) ≠ h n + h (n + K / Nat.gcd S K + 1))).card : ℝ) *
      (⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (61 : ℝ)) / (3 * (2 / 3 ^ 61)))⌉₊ : ℝ) := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  exact LevelGcdShiftCount.gcd_shift_switch_count (c := (2 / 3 ^ 61 : ℝ)) (μ := (61 : ℝ)) hK hg
    hx hodd hinj hstep hh hhp he (by norm_num) (by norm_num)
    (LevelUnconditional.measure_at (by omega) h32)

end CollatzConjecture.LevelUnconditionalAnyGcd
