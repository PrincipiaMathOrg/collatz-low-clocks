import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichSummary

/-! Fc012PeakSandwichConsumer for lean-d6f5af41a197: consumer
packaging of the landed sandwich. Epeak s 2 (2s) tends to 5/8,
the gap 5/8 - Epeak s 2 (2s) is summable by the sandwich bound
0 <= gap <= 4*(2/3)^s for s >= 16, and for s >= 16 the explicit
numeric enclosure 61/100 <= Epeak s 2 (2s) <= 5/8 with gap <= 1/100
holds. Conditional on the Stage1 Epeak definition; Gamma and
concrete E_peak identification NOT established. Collatz not proved. -/
namespace Fc012PeakSandwichConsumer

open Fc012CorrectedStage1 Filter Topology

theorem Epeak_tendsto_five_eighths :
    Tendsto (fun s : ℕ => Epeak s 2 (2 * s)) atTop (nhds (5 / 8 : ℝ)) := by
  have hgap : Tendsto (fun s : ℕ => (5 / 8 : ℝ) - Epeak s 2 (2 * s))
      atTop (nhds 0) := by
    refine squeeze_zero' (g := fun s : ℕ => 4 * (2 / 3 : ℝ) ^ s) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 16] with s hs
      have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
      have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ s := by positivity
      linarith [h.2.2.1, hpow]
    · filter_upwards [eventually_ge_atTop 16] with s hs
      exact (Fc012PeakSandwichSummary.Epeak_sandwich_summary hs).2.2.2
    · have h : Tendsto (fun s : ℕ => (2 / 3 : ℝ) ^ s)
          atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h4 := h.const_mul 4
      simpa using h4
  have h2 : Tendsto (fun s : ℕ => (5 / 8 : ℝ) - ((5 / 8 : ℝ) - Epeak s 2 (2 * s)))
      atTop (nhds ((5 / 8 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hgap
  rw [sub_zero] at h2
  exact Tendsto.congr (fun s : ℕ => by ring) h2

theorem gap_summable :
    Summable (fun s : ℕ => (5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
  rw [← summable_nat_add_iff 16]
  have hgeo : Summable (fun n : ℕ => (4 * (2 / 3 : ℝ) ^ 16) * (2 / 3 : ℝ) ^ n) :=
    Summable.mul_left (4 * (2 / 3 : ℝ) ^ 16)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded hgeo (fun n => ?_)
  have hs : 16 ≤ n + 16 := by omega
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ (n + 16) := by positivity
  have heq : (4 * (2 / 3 : ℝ) ^ 16) * (2 / 3 : ℝ) ^ n
      = 4 * (2 / 3 : ℝ) ^ (n + 16) := by
    rw [pow_add]; ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.2.2.1, hpow])]
  exact h.2.2.2

theorem numeric_enclosure {s : ℕ} (hs : 16 ≤ s) :
    (61 / 100 : ℝ) ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8
      ∧ (5 / 8 : ℝ) - Epeak s 2 (2 * s) ≤ 1 / 100 := by
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have hnum : (4 : ℝ) * (2 / 3 : ℝ) ^ 16 ≤ 1 / 100 := by norm_num
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ s := by positivity
  refine ⟨by linarith [h.1, hpow, hnum], by linarith [h.2.1, hpos],
    by linarith [h.2.2.2, hpow, hnum]⟩

end Fc012PeakSandwichConsumer
