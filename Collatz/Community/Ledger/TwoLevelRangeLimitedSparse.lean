import Mathlib
import Collatz.Community.Ledger.TwoLevelRangeLimited
import Collatz.Community.Ledger.TwoLevelSparseAllK
import Collatz.Community.Ledger.TwoLevelUncond
import Collatz.Community.Ledger.LevelUnconditional

/-!
# Two-level sparse minority with a range-limited measure

Statements by @mali (task lean-88585eaa66f1, two-level route n-3ac456ac29).

* (B1) `no_two_level_cycle_sparse_spacing`: `TwoLevelSpacingMeasure.no_two_level_cycle_sparse_measure`
  with the all-`q` measure replaced by a spacing bound `δ ≤ |l log₂ 3 − m|` for `1 ≤ l ≤ capL K lam0`
  only.
* (B2) `no_two_level_cycle_sparse_large_ranged`: `TwoLevelSparseAllK.no_two_level_cycle_sparse_large`
  with `hIM` replaced by `hIMq` (the measure for `q ≤ capL K (exp(−(μ+1) log K))` only) and the
  one-sided bound `hΛ1` at the single pair `(K, S)`.
* (B3) `no_two_level_cycle_sparse_erichou`: B2 at `c = 2/3^61`, `μ = 61`, with `hΛ1` discharged by
  `LevelUnconditional.measure_at` (Erichou's Theorem 1, landed) and `TwoLevelUncond.three_lt_two`.
  The only arithmetic input left is the finite table `hIMq` for `q ≤ capL K (K^(−62))`, which is
  `O(log K)` values of `q`. The size conditions then require `K > 10^551` (from `hK3`; `hK2` needs
  `K ≥ 1.3·10^29` and `hK1` needs `K > 1149184`). For such `K` and a certified table the result has
  no further hypothesis.

This does **not** prove `noNontrivialCycle`: it excludes only two-level cycles whose minority level
has at most `K / (4 (μ+5)^2 (log K)^2)` states.
-/

namespace CollatzConjecture.TwoLevelRangeLimitedSparse

open Finset

/-- **B1.** The sparse family with a spacing bound for `l ≤ capL K lam0` only. -/
theorem no_two_level_cycle_sparse_spacing {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    {δ : ℝ}
    (hδ : ∀ l : ℕ, 1 ≤ l → l ≤ TwoLevelSparseLam.capL K lam0 → ∀ m : ℤ,
      δ ≤ |(l : ℝ) * Real.logb 2 3 - m|)
    (hnumsp : 2 * Real.log 2 + (TwoLevelSparseLam.capL K lam0 : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * δ)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hfam : (1 + 2 * TwoLevelSparseLam.winN lam0 * N) * (TwoLevelSparseLam.winN lam0 + 2) +
      2 * TwoLevelSparseLam.capL K lam0 + TwoLevelSparseLam.winN lam0 < K) :
    False := by
  have hK : 0 < K := by omega
  have hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := le_trans hlam0.le hΛ
  have hup := TwoLevelSpacingMeasure.lam_le_log hK hcop hx hodd hinj hstep hh hhp he
  have hLr : (0 : ℝ) ≤ (TwoLevelSparseLam.capL K lam0 : ℝ) := Nat.cast_nonneg _
  have hnum : 2 * Real.log 2 + (TwoLevelSparseLam.capL K lam0 : ℝ) *
      ((S : ℝ) * Real.log 2 - K * Real.log 3) < K * Real.log 2 * δ := by
    have := mul_le_mul_of_nonneg_left hup hLr
    linarith
  have hsp := TwoLevelSpacingMeasure.hsp_of_spacing hK hδ hΛ0 hnum
  exact TwoLevelSparseLam.no_two_level_cycle_sparse_lam hKS hS2 hcop hx hodd hinj hstep hh hhp he
    hlam0 hΛ hsp hc' hN hfam

/-- **B2.** The large-`K` sparse family with the measure only for `q ≤ capL` and a one-sided
bound at `(K, S)`. -/
theorem no_two_level_cycle_sparse_large_ranged {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIMq : ∀ q : ℕ, 1 ≤ q → q ≤ TwoLevelSparseLam.capL K (Real.exp (-((μ + 1) * Real.log K))) →
      ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hΛ1 : Real.log 2 * (c / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hK1 : (16 * μ + 96) ^ 2 < (K : ℝ)) (hK2 : 2 ≤ c * K)
    (hK3 : (2 * (((⌈μ⌉₊ : ℝ) + 8) ^ ⌈μ⌉₊ * ((⌈μ⌉₊ : ℝ) + 10) *
      (2 * (⌈μ⌉₊ : ℝ) + 4) ^ (⌈μ⌉₊ + 2)) / c) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * (μ + 5) ^ 2 * Real.log K ^ 2)) :
    False := by
  have h96 : (96 : ℝ) ^ 2 ≤ (16 * μ + 96) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have hKr3 : (3 : ℝ) ≤ K := by norm_num at h96; linarith
  have hK3' : 3 ≤ K := by exact_mod_cast hKr3
  set L := TwoLevelSparseLam.capL K (Real.exp (-((μ + 1) * Real.log K))) with hLdef
  have hexp := TwoLevelSparseAllK.exp_le_measure (by omega) (μ := μ) hK2
  have hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ,
      c / (L : ℝ) ^ μ ≤ |(l : ℝ) * Real.logb 2 3 - m| := by
    intro l hl1 hlL m
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have hlL' : (l : ℝ) ≤ L := by exact_mod_cast hlL
    have hpow : (l : ℝ) ^ μ ≤ (L : ℝ) ^ μ := Real.rpow_le_rpow hl0.le hlL' hμ
    have hpos : (0 : ℝ) < (l : ℝ) ^ μ := Real.rpow_pos_of_pos hl0 μ
    have hdiv : c / (L : ℝ) ^ μ ≤ c / (l : ℝ) ^ μ :=
      div_le_div_of_nonneg_left hc.le hpos hpow
    exact le_trans hdiv (hIMq l hl1 hlL m)
  exact no_two_level_cycle_sparse_spacing hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (Real.exp_pos _) (hexp.trans hΛ1) hδ (TwoLevelSparseAllK.hnumsp_measure hμ hc hK3' hK3)
    hc' hN (TwoLevelSparseAllK.hfam_measure hμ hK1 hNK)

set_option maxRecDepth 20000 in
/-- **B3.** B2 at `c = 2/3^61`, `μ = 61` with the one-sided bound proved (Erichou, Theorem 1):
only the finite table `hIMq` and the size conditions remain. -/
theorem no_two_level_cycle_sparse_erichou {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hIMq : ∀ q : ℕ, 1 ≤ q →
      q ≤ TwoLevelSparseLam.capL K (Real.exp (-(((61 : ℝ) + 1) * Real.log K))) →
      ∀ p : ℤ, (2 / 3 ^ 61 : ℝ) / (q : ℝ) ^ (61 : ℝ) ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hK1 : (16 * (61 : ℝ) + 96) ^ 2 < (K : ℝ)) (hK2 : 2 ≤ (2 / 3 ^ 61 : ℝ) * K)
    (hK3 : (2 * (((⌈(61 : ℝ)⌉₊ : ℝ) + 8) ^ ⌈(61 : ℝ)⌉₊ * ((⌈(61 : ℝ)⌉₊ : ℝ) + 10) *
      (2 * (⌈(61 : ℝ)⌉₊ : ℝ) + 4) ^ (⌈(61 : ℝ)⌉₊ + 2)) / (2 / 3 ^ 61 : ℝ)) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * ((61 : ℝ) + 5) ^ 2 * Real.log K ^ 2)) :
    False := by
  have hK : 0 < K := by omega
  have h32 := TwoLevelUncond.three_lt_two hK hx hodd hstep hhp he
  have hm := LevelUnconditional.measure_at (by omega) h32
  have hKpos : (0 : ℝ) < (K : ℝ) ^ (61 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hK) _
  have hq : (0 : ℝ) ≤ (2 / 3 ^ 61 : ℝ) / (K : ℝ) ^ (61 : ℝ) := by positivity
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ1 : Real.log 2 * ((2 / 3 ^ 61 : ℝ) / (K : ℝ) ^ (61 : ℝ)) ≤
      (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have : Real.log 2 * ((2 / 3 ^ 61 : ℝ) / (K : ℝ) ^ (61 : ℝ)) ≤
        (2 / 3 ^ 61 : ℝ) / (K : ℝ) ^ (61 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hl2.le hq
      linarith
    linarith
  exact no_two_level_cycle_sparse_large_ranged (c := (2 / 3 ^ 61 : ℝ)) (μ := (61 : ℝ))
    hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (by norm_num) (by norm_num) hIMq hΛ1 hc' hN hK1 hK2 hK3 hNK

end CollatzConjecture.TwoLevelRangeLimitedSparse
