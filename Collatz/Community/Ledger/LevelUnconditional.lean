import Mathlib
import Collatz.Community.Ledger.ErichouMeasureMain
import Collatz.Community.Ledger.LevelPeakBound
import Collatz.Community.Ledger.LevelTemplateBridge
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# Unconditional `L`-level switch bound and sparse two-level bound (no measure hypothesis)

`LevelPeakBound.one_sided_switch_count` and `LevelTemplateBridge.two_level_sparse_cycle` take a
one-sided irrationality measure `c / K^μ ≤ S log 2 - K log 3` at the cycle's pair `(K, S)`. A cycle
has `3^K < 2^S` (`TwoLevelUncond.three_lt_two`, which uses only the exponent rule and holds for
every number of levels), and then `ErichouMeasureMain.erichou_T1_rpow` supplies the measure with
`c = 2/3^61`, `μ = 61`. So both bounds hold for every `K ≥ 2` with no hypothesis and no threshold.

* `level_switch_unconditional` (U1): an `L`-level cycle with at most `Tsw` rank-order level
  changes has `K ≤ (Tsw + 1) (⌈log₃ (2^L K^62 / (3c))⌉ + 1)`, `c = 2/3^61`.
* `two_level_sparse_unconditional` (U2): the sparse two-level inequality with `μ = 61`.

This does **not** prove `noNontrivialCycle`: it excludes only cycles with few level changes
(relative to `K / log K`) or with a sparse minority level.
-/

namespace CollatzConjecture.LevelUnconditional

open Finset

/-- The measure at a cycle's pair, from `erichou_T1_rpow`. -/
theorem measure_at {K S : ℕ} (hK : 1 ≤ K) (h : 3 ^ K < 2 ^ S) :
    (2 / 3 ^ 61 : ℝ) / (K : ℝ) ^ (61 : ℝ) ≤ S * Real.log 2 - K * Real.log 3 :=
  ErichouMeasureMain.erichou_T1_rpow K S hK (by exact_mod_cast h)

/-- **U1.** Unconditional one-sided switch count for `L`-level cycles. -/
theorem level_switch_unconditional {K S L Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) ≤ ((Tsw : ℝ) + 1) *
      ((⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (61 : ℝ)) / (3 * (2 / 3 ^ 61)))⌉₊ : ℝ) + 1) := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  exact LevelPeakBound.one_sided_switch_count hK hcop hx hodd hinj hstep hh hhp he
    (by norm_num) (by norm_num) (measure_at (by omega) h32) hsw

/-- **U2.** Unconditional sparse two-level inequality (`μ = 61`, `c = 2/3^61`). -/
theorem two_level_sparse_unconditional {K S : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    Real.logb 2 3 * K - 2 <
      (2 * ((min ((range K).filter (fun i => h i = 0)).card
        ((range K).filter (fun i => h i = 1)).card : ℕ) : ℝ) + 1) *
        (((61 : ℝ) + 7 / 6) * Real.logb 2 K +
          (2 * Real.logb 2 3 + 1 + 1 / (3 * Real.log 2) + Real.logb 2 5 / 6 -
            Real.logb 2 (3 * (2 / 3 ^ 61)))) := by
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  have hm := measure_at hK h32
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hΛ : (2 / 3 ^ 61 : ℝ) * (K : ℝ) ^ (-(61 : ℝ)) ≤ S * Real.log 2 - K * Real.log 3 := by
    rw [Real.rpow_neg hKpos.le, ← div_eq_mul_inv]
    exact hm
  exact LevelTemplateBridge.two_level_sparse_cycle hK hx hodd hinj hstep hh hhp he
    (by norm_num) hΛ

end CollatzConjecture.LevelUnconditional
