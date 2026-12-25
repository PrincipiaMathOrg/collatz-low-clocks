import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichConsumer
import Collatz.Community.Ledger.Fc012PeakSandwichSummary

/-! Fc012PeakSandwichTail for lean-4af36bef2e56: geometric tail
bound for the Epeak gap, shifted tsum bound, and Cauchy packaging.
Conditional on the Stage1 Epeak definition; Gamma and concrete
E_peak identification NOT established. Collatz not proved. -/
namespace Fc012PeakSandwichTail

open Fc012CorrectedStage1 Filter Topology

theorem gap_nonneg_le {s : ℕ} (hs : 16 ≤ s) :
    0 ≤ (5 / 8 : ℝ) - Epeak s 2 (2 * s)
      ∧ (5 / 8 : ℝ) - Epeak s 2 (2 * s) ≤ 4 * (2 / 3 : ℝ) ^ s := by
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ s := by positivity
  constructor
  · linarith [h.2.1, hpow]
  · exact h.2.2.2

theorem tail_gap_le {N : ℕ} (hN : 16 ≤ N) (k : ℕ) :
    ∑ s ∈ Finset.Ico N (N + k), ((5 / 8 : ℝ) - Epeak s 2 (2 * s))
      ≤ 12 * (2 / 3 : ℝ) ^ N - 12 * (2 / 3 : ℝ) ^ (N + k) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have htop : N ≤ N + k := by omega
      rw [show N + (k + 1) = (N + k) + 1 by ring,
        Finset.sum_Ico_succ_top htop]
      have hs : 16 ≤ N + k := by omega
      have hgap := (gap_nonneg_le hs).2
      have hpow : (2 / 3 : ℝ) ^ (N + k + 1)
          = (2 / 3) * (2 / 3 : ℝ) ^ (N + k) := by
        exact pow_succ' _ _
      linarith [ih, hgap, hpow]

theorem tail_gap_le' {N : ℕ} (hN : 16 ≤ N) (k : ℕ) :
    ∑ s ∈ Finset.Ico N (N + k), ((5 / 8 : ℝ) - Epeak s 2 (2 * s))
      ≤ 12 * (2 / 3 : ℝ) ^ N := by
  have h := tail_gap_le hN k
  have hpow : (0 : ℝ) ≤ 12 * (2 / 3 : ℝ) ^ (N + k) := by positivity
  linarith

theorem tail_gap_numeric (k : ℕ) :
    ∑ s ∈ Finset.Ico 16 (16 + k), ((5 / 8 : ℝ) - Epeak s 2 (2 * s))
      < 1 / 50 := by
  have h := tail_gap_le' (le_refl 16) k
  have h4 : (2 / 3 : ℝ) ^ 4 < 1 / 5 := by norm_num
  have h16 : (2 / 3 : ℝ) ^ 16 < (1 / 5 : ℝ) ^ 4 := by
    have heq : (2 / 3 : ℝ) ^ 16 = ((2 / 3 : ℝ) ^ 4) ^ 4 := by
      rw [← pow_mul]
    rw [heq]
    exact pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have hnum : (12 : ℝ) * (2 / 3) ^ 16 < 1 / 50 := by
    have h625 : (1 / 5 : ℝ) ^ 4 = 1 / 625 := by norm_num
    linarith [h16, h625]
  linarith

theorem shifted_gap_summable :
    Summable (fun n : ℕ => (5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16))) := by
  have hgeo : Summable (fun n : ℕ => (4 * (2 / 3 : ℝ) ^ 16) * (2 / 3 : ℝ) ^ n) :=
    Summable.mul_left (4 * (2 / 3 : ℝ) ^ 16)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded hgeo (fun n => ?_)
  have hs : 16 ≤ n + 16 := by omega
  have hgap := gap_nonneg_le hs
  have heq : (4 * (2 / 3 : ℝ) ^ 16) * (2 / 3 : ℝ) ^ n
      = 4 * (2 / 3 : ℝ) ^ (n + 16) := by
    rw [pow_add]; ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg hgap.1]
  exact hgap.2

theorem shifted_tsum_gap_le :
    ∑' n : ℕ, ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))
      ≤ 12 * (2 / 3 : ℝ) ^ 16 := by
  have hsum := shifted_gap_summable.hasSum
  have hlim : Tendsto
      (fun k : ℕ => ∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16))))
      atTop (nhds (∑' n : ℕ,
        ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16))))) :=
    hsum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
  filter_upwards with k
  have heq : ∑ n ∈ Finset.range k,
        ((5 / 8 : ℝ) - Epeak (n + 16) 2 (2 * (n + 16)))
      = ∑ s ∈ Finset.Ico 16 (16 + k),
        ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm n 16]
  rw [heq]
  exact tail_gap_le' (le_refl 16) k

theorem Epeak_cauchySeq :
    CauchySeq (fun s : ℕ => Epeak s 2 (2 * s)) := by
  exact Cauchy.mono cauchy_nhds
    Fc012PeakSandwichConsumer.Epeak_tendsto_five_eighths

end Fc012PeakSandwichTail
