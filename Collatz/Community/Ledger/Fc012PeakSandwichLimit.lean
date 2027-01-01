import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichSummary

/-! Fc012PeakSandwichLimit for lean-0f0d6887cae1 successor:
limit form of the finite-s sandwich. For s >= 16 the gap
5/8 - Epeak s 2 (2s) is between (2/3)^s and 4*(2/3)^s, hence
positive, Epeak s 2 (2s) < 5/8, and the gap tends to 0 as
s -> infinity. Conditional on the Stage1 Epeak definition;
Gamma and concrete E_peak identification NOT established.
Collatz not proved. -/
namespace Fc012PeakSandwichLimit

open Fc012CorrectedStage1 Filter Topology

theorem gap_pos {s : ℕ} (hs : 16 ≤ s) :
    0 < 5 / 8 - Epeak s 2 (2 * s) := by
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ s := by positivity
  linarith [h.2.2.1, hpow]

theorem Epeak_lt_five_eighths {s : ℕ} (hs : 16 ≤ s) :
    Epeak s 2 (2 * s) < 5 / 8 := by
  have h := gap_pos hs
  linarith

theorem Epeak_pos {s : ℕ} (hs : 16 ≤ s) :
    0 < Epeak s 2 (2 * s) := by
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have hnum : (2 / 3 : ℝ) ^ 16 < 5 / 32 := by norm_num
  linarith [h.1, hpow, hnum]

theorem gap_tendsto_zero :
    Tendsto (fun s : ℕ => 5 / 8 - Epeak s 2 (2 * s))
      atTop (nhds 0) := by
  refine squeeze_zero' (g := fun s : ℕ => 4 * (2 / 3 : ℝ) ^ s) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with s hs
    exact (gap_pos hs).le
  · filter_upwards [eventually_ge_atTop 16] with s hs
    exact (Fc012PeakSandwichSummary.Epeak_sandwich_summary hs).2.2.2
  · have h : Tendsto (fun s : ℕ => (2 / 3 : ℝ) ^ s)
        atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h4 := h.const_mul 4
    simpa using h4

end Fc012PeakSandwichLimit
