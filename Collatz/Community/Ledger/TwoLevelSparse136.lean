import Mathlib
import Collatz.Community.Ledger.TwoLevelRangeLimitedSparse
import Collatz.Community.Ledger.ErichouMeasure136T2

/-!
# Sparse two-level cycles with `K > 10^226` do not exist: unconditional

@mali's `TwoLevelRangeLimitedSparse.no_two_level_cycle_sparse_large_ranged` (B2) excludes a sparse
two-level cycle given (i) the measure `c/q^μ ≤ |q log₂ 3 - p|` for `q ≤ capL` (`hIMq`), (ii) the measure
at the pair (`hΛ1`) and (iii) three size conditions on `K`. Its `μ = 61` instance (B3) still kept
`hIMq` as a finite-table hypothesis, since only the side `2^S > 3^K` was formalized.

With both sides at `μ = 68/5` (`ErichouMeasure136T2.two_sided_136`:
`10^(-68)/q^(68/5) ≤ |q log₂ 3 - p|` for all `q ≥ 1`, `p`) every hypothesis is discharged:
* `hIMq` from `two_sided_136`, `hΛ1` from `ErichouMeasure136.erichou136_T1` (`10^(-53) ≥ 10^(-68)`);
* `⌈68/5⌉₊ = 14`, and `(2 · 22^14 · 24 · 32^16 · 10^68)^2 < 10^226`, `(16 · 68/5 + 96)^2 < 10^226`,
  `2 ≤ 10^(-68) K` all follow from `10^226 < K`.

`no_two_level_cycle_sparse_136`: there is no two-level `3x+1` cycle (`h i ≤ 1`, `gcd(S,K) = 1`,
`K + 3 ≤ S < 2K`) with `K > 10^226` in which one level is used at most
`K / (4 (68/5 + 5)^2 (log K)^2)` times. No outside hypothesis.

This does **not** prove `noNontrivialCycle`: dense two-level cycles, cycles with more levels and
`K ≤ 10^226` are not covered here.
-/

namespace CollatzConjecture.TwoLevelSparse136

open Finset

set_option maxRecDepth 20000

theorem ceil_mu : ⌈(68 : ℝ) / 5⌉₊ = 14 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- **Sparse two-level cycles with `K > 10^226` do not exist** (no hypothesis). -/
theorem no_two_level_cycle_sparse_136 {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hK : (10 : ℝ) ^ 226 < K)
    (hNK : (N : ℝ) ≤ K / (4 * ((68 : ℝ) / 5 + 5) ^ 2 * Real.log K ^ 2)) :
    False := by
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  have hT1 := ErichouMeasure136.erichou136_T1 K S hK0 (by exact_mod_cast h32)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpow : 0 < (K : ℝ) ^ ((68 : ℝ) / 5) := by
    have : (0 : ℝ) < K := by exact_mod_cast hK0
    positivity
  have hΛ1 : Real.log 2 * ((10 : ℝ) ^ (-68 : ℤ) / (K : ℝ) ^ ((68 : ℝ) / 5)) ≤
      (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have heq : (S : ℝ) - K * Real.logb 2 3 = (S * Real.log 2 - K * Real.log 3) / Real.log 2 := by
      rw [Real.logb]; field_simp
    rw [heq, le_div_iff₀ hl2] at hT1
    have h53 : (10 : ℝ) ^ (-68 : ℤ) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤
        (10 : ℝ) ^ (-53 : ℤ) / (K : ℝ) ^ ((68 : ℝ) / 5) :=
      div_le_div_of_nonneg_right (by norm_num) hKpow.le
    nlinarith
  apply TwoLevelRangeLimitedSparse.no_two_level_cycle_sparse_large_ranged (c := (10 : ℝ) ^ (-68 : ℤ))
    (μ := (68 : ℝ) / 5) hKS hS2 hcop hx hodd hinj hstep hh hhp he (by positivity) (by norm_num)
    (fun q hq _ p => ErichouMeasure136T2.two_sided_136 q hq p) hΛ1 hc' hN
  · -- hK1
    have : (16 * ((68 : ℝ) / 5) + 96) ^ 2 < 10 ^ 226 := by norm_num
    linarith
  · -- hK2
    have : (2 : ℝ) * 10 ^ 68 ≤ 10 ^ 226 := by norm_num
    have hK' : (2 : ℝ) * 10 ^ 68 ≤ K := by linarith
    have e : (10 : ℝ) ^ (-68 : ℤ) = 1 / 10 ^ 68 := by norm_num
    rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · -- hK3
    rw [ceil_mu]
    have : (2 * ((((14 : ℕ) : ℝ) + 8) ^ 14 * (((14 : ℕ) : ℝ) + 10) *
        (2 * ((14 : ℕ) : ℝ) + 4) ^ (14 + 2)) / (10 : ℝ) ^ (-68 : ℤ)) ^ 2 < 10 ^ 226 := by
      norm_num
    linarith
  · exact hNK

end CollatzConjecture.TwoLevelSparse136
