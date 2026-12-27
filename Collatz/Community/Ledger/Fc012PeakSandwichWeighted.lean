import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichUniform

/-! Fc012PeakSandwichWeighted. First-moment weighted gap bound via elementary
n <= 8*(9/8)^n comparison to ratio 3/4 geometric.
Abstract/conditional; Gamma/concrete NOT established.
Collatz not proved. -/
namespace Fc012PeakSandwichWeighted

open Fc012CorrectedStage1 Filter Topology

theorem nat_le_eight_mul_pow (n : ℕ) :
    (n : ℝ) ≤ 8 * (9 / 8 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hx : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ k := by
      apply one_le_pow₀
      norm_num
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, pow_succ]
    nlinarith [ih, hx]

theorem weighted_gap_le {N n : ℕ} (hN : 16 ≤ N) :
    (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n := by
  have hs : 16 ≤ n + N := by omega
  have hgap := Fc012PeakSandwichTail.gap_nonneg_le hs
  have hn : (0 : ℝ) ≤ n := by positivity
  have h1 : (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ n * (4 * (2 / 3 : ℝ) ^ (n + N)) :=
    mul_le_mul_of_nonneg_left hgap.2 hn
  have h2 : (n : ℝ) * (4 * (2 / 3 : ℝ) ^ (n + N))
      = (4 * (2 / 3 : ℝ) ^ N) * ((n : ℝ) * (2 / 3 : ℝ) ^ n) := by
    rw [pow_add]; ring
  have h3 : (n : ℝ) * (2 / 3 : ℝ) ^ n ≤ 8 * (3 / 4 : ℝ) ^ n := by
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right (nat_le_eight_mul_pow n) hpow
    have heq : 8 * (9 / 8 : ℝ) ^ n * (2 / 3 : ℝ) ^ n
        = 8 * (3 / 4 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    linarith [hmul, heq.le]
  have h4 : (0 : ℝ) ≤ 4 * (2 / 3 : ℝ) ^ N := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have heq2 : (4 * (2 / 3 : ℝ) ^ N) * (8 * (3 / 4 : ℝ) ^ n)
      = (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n := by ring
  linarith [h1, h2.le, h5, heq2.le]

theorem weighted_summable_of_ge {N : ℕ} (hN : 16 ≤ N) :
    Summable (fun n : ℕ =>
      (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))) := by
  have hgeo : Summable (fun n : ℕ => (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n) :=
    Summable.mul_left (32 * (2 / 3 : ℝ) ^ N)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded hgeo (fun n => ?_)
  have hs : 16 ≤ n + N := by omega
  have hgap := Fc012PeakSandwichTail.gap_nonneg_le hs
  have hnonneg : (0 : ℝ) ≤
      (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) :=
    mul_nonneg (by positivity) hgap.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact weighted_gap_le hN

theorem weighted_tsum_le_of_ge {N : ℕ} (hN : 16 ≤ N) :
    ∑' n : ℕ, (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ 128 * (2 / 3 : ℝ) ^ N := by
  have hgeo : Summable (fun n : ℕ => (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n) :=
    Summable.mul_left (32 * (2 / 3 : ℝ) ^ N)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hle : ∑' n : ℕ, (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ ∑' n : ℕ, (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n := by
    refine Summable.tsum_le_of_sum_le (weighted_summable_of_ge hN) (fun s => ?_)
    refine le_trans (Finset.sum_le_sum (fun n _ => weighted_gap_le hN)) ?_
    exact Summable.sum_le_tsum s (fun n _ => by positivity) hgeo
  have htsum : ∑' n : ℕ, (32 * (2 / 3 : ℝ) ^ N) * (3 / 4 : ℝ) ^ n
      = 128 * (2 / 3 : ℝ) ^ N := by
    have hInv : (1 - (3 / 4 : ℝ))⁻¹ = 4 := by norm_num
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hInv]
    ring
  linarith [hle, htsum.le]

theorem weighted_tsum_numeric :
    ∑' n : ℕ, (n : ℝ) * ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))
      < 1 / 5 := by
  have h := weighted_tsum_le_of_ge (le_refl 16)
  have h8 : (2 / 3 : ℝ) ^ 8 < 391 / 10000 := by norm_num
  have h16 : (2 / 3 : ℝ) ^ 16 < (391 / 10000 : ℝ) ^ 2 := by
    have heq : (2 / 3 : ℝ) ^ 16 = ((2 / 3 : ℝ) ^ 8) ^ 2 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h8 (by positivity) (by norm_num)
  have hnum : 128 * (2 / 3 : ℝ) ^ 16 < 1 / 5 := by
    have hsq : (391 / 10000 : ℝ) ^ 2 = 152881 / 100000000 := by norm_num
    linarith [h16, hsq]
  linarith [h, hnum]

end Fc012PeakSandwichWeighted
