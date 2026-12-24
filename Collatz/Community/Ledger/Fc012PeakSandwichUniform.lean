import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichTail

/-! Fc012PeakSandwichUniform backup draft (do not submit until
delegated): uniform-in-s enclosure for s >= N and general shifted
tsum gap bound. Conditional on Stage1 Epeak; Gamma/concrete NOT
established. Collatz not proved. -/
namespace Fc012PeakSandwichUniform

open Fc012CorrectedStage1 Filter Topology

theorem gap_le_of_ge {N s : ℕ} (hN : 16 ≤ N) (hs : N ≤ s) :
    (5 / 8 : ℝ) - Epeak s 2 (2 * s) ≤ 4 * (2 / 3 : ℝ) ^ N := by
  have h := (Fc012PeakSandwichTail.gap_nonneg_le (le_trans hN hs)).2
  have hpow : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  linarith

theorem Epeak_enclosure_of_ge {N s : ℕ} (hN : 16 ≤ N) (hs : N ≤ s) :
    (5 / 8 : ℝ) - 4 * (2 / 3 : ℝ) ^ N ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8 := by
  have h1 := gap_le_of_ge hN hs
  have h2 := (Fc012PeakSandwichTail.gap_nonneg_le (le_trans hN hs)).1
  constructor <;> linarith

theorem Epeak_enclosure_24 {s : ℕ} (hs : 24 ≤ s) :
    (5 / 8 : ℝ) - 1 / 1000 ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8 := by
  have h := Epeak_enclosure_of_ge (by norm_num) hs
  have h4 : (2 / 3 : ℝ) ^ 4 < 1 / 5 := by norm_num
  have h24 : (2 / 3 : ℝ) ^ 24 < (1 / 5 : ℝ) ^ 6 := by
    have heq : (2 / 3 : ℝ) ^ 24 = ((2 / 3 : ℝ) ^ 4) ^ 6 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have hnum : (4 : ℝ) * (2 / 3 : ℝ) ^ 24 ≤ 1 / 1000 := by
    have h15625 : (1 / 5 : ℝ) ^ 6 = 1 / 15625 := by norm_num
    linarith [h24, h15625]
  constructor <;> linarith [h.1, h.2, hnum]

theorem shifted_gap_summable_of_ge {N : ℕ} (hN : 16 ≤ N) :
    Summable (fun n : ℕ => (5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))) := by
  have hgeo : Summable (fun n : ℕ => (4 * (2 / 3 : ℝ) ^ N) * (2 / 3 : ℝ) ^ n) :=
    Summable.mul_left (4 * (2 / 3 : ℝ) ^ N)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded hgeo (fun n => ?_)
  have hs : 16 ≤ n + N := by omega
  have hgap := Fc012PeakSandwichTail.gap_nonneg_le hs
  have heq : (4 * (2 / 3 : ℝ) ^ N) * (2 / 3 : ℝ) ^ n
      = 4 * (2 / 3 : ℝ) ^ (n + N) := by
    rw [pow_add]; ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg hgap.1]
  exact hgap.2

theorem shifted_tsum_gap_le_of_ge {N : ℕ} (hN : 16 ≤ N) :
    ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      ≤ 12 * (2 / 3 : ℝ) ^ N := by
  have hsum := (shifted_gap_summable_of_ge hN).hasSum
  have hlim : Tendsto
      (fun k : ℕ => ∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))))
      atTop (nhds (∑' n : ℕ,
        ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N))))) :=
    hsum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
  filter_upwards with k
  have heq : ∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + N) 2 (2 * (n + N)))
      = ∑ s ∈ Finset.Ico N (N + k),
        ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm n N]
  rw [heq]
  exact Fc012PeakSandwichTail.tail_gap_le' hN k

end Fc012PeakSandwichUniform
