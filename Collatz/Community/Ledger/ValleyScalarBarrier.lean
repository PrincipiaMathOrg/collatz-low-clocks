import Mathlib

/-!
An independent boundary check for the numerical component of the existing Cycle
Arithmetic route. The witness below is a tuple of scalar parameters, not an
integral Collatz cycle or a word-realization claim.

The proof of the logarithm enclosure uses Mathlib's logarithm-series estimates,
as in ValleyDiophantine's accepted finite certificates. No outside logarithm
bound, cycle-exclusion assertion, or computational axiom is assumed.
-/

namespace CollatzConjecture.ValleyScalarBarrier

open Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 400

private def partialLog (a n : ℕ) : ℚ :=
  ∑ i ∈ range n, (1 / (a : ℚ)) ^ (2 * i + 1) / (2 * i + 1)

private def errorLog (a n : ℕ) : ℚ :=
  (1 / (a : ℚ)) ^ (2 * n + 1) / (1 - (1 / (a : ℚ)) ^ 2)

private theorem analytic_log_bounds (a n : ℕ) (ha : 1 < a) :
    ((2 * partialLog a n : ℚ) : ℝ) ≤
        Real.log ((1 + 1 / (a : ℝ)) / (1 - 1 / (a : ℝ))) ∧
    Real.log ((1 + 1 / (a : ℝ)) / (1 - 1 / (a : ℝ))) ≤
        ((2 * (partialLog a n + errorLog a n) : ℚ) : ℝ) := by
  have hac : (1 : ℝ) < a := by exact_mod_cast ha
  have hlt : 1 / (a : ℝ) < 1 := (div_lt_one (by positivity)).mpr hac
  have hlo := Real.sum_range_le_log_div (by positivity : 0 ≤ 1 / (a : ℝ)) hlt n
  have hhi := Real.log_div_le_sum_range_add
    (by positivity : 0 ≤ 1 / (a : ℝ)) hlt n
  unfold partialLog errorLog
  push_cast
  constructor <;> linarith

private theorem log2_bounds :
    (6931471805599453 : ℝ) / 10^16 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599454 : ℝ) / 10^16 := by
  have h := analytic_log_bounds 3 17 (by decide)
  norm_num only [show (1 + 1/(3:ℝ))/(1 - 1/(3:ℝ)) = 2 by norm_num] at h
  have hL : (6931471805599453 : ℚ) / 10^16 ≤ 2 * partialLog 3 17 :=
    by decide +kernel
  have hU : 2 * (partialLog 3 17 + errorLog 3 17) ≤
      (6931471805599454 : ℚ) / 10^16 := by decide +kernel
  have hl := Rat.cast_le (K := ℝ) |>.mpr hL
  have hu := Rat.cast_le (K := ℝ) |>.mpr hU
  push_cast at hl hu h
  exact ⟨hl.trans h.1, h.2.trans hu⟩

private theorem log3_bounds :
    (10986122886681096 : ℝ) / 10^16 ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122886681097 : ℝ) / 10^16 := by
  have h := analytic_log_bounds 2 29 (by decide)
  norm_num only [show (1 + 1/(2:ℝ))/(1 - 1/(2:ℝ)) = 3 by norm_num] at h
  have hL : (10986122886681096 : ℚ) / 10^16 ≤ 2 * partialLog 2 29 :=
    by decide +kernel
  have hU : 2 * (partialLog 2 29 + errorLog 2 29) ≤
      (10986122886681097 : ℚ) / 10^16 := by decide +kernel
  have hl := Rat.cast_le (K := ℝ) |>.mpr hL
  have hu := Rat.cast_le (K := ℝ) |>.mpr hU
  push_cast at hl hu h
  exact ⟨hl.trans h.1, h.2.trans hu⟩

/-- These scalar inequalities alone cannot exclude twelve valleys. The witness
does not assert the existence of a Collatz word with these parameters. -/
theorem twelve_valley_scalar_witness :
    ∃ k s M : ℕ, 3631 ≤ k ∧ k < 2^334 ∧ 10^6 < M ∧
      (k : ℝ) ≤ 1488 * Real.log M ∧
      0 < (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ∧
      (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
        24 / ((M : ℝ) - 1) := by
  refine ⟨15601, 24727, 1000001, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2^19)
      (by norm_num : (2 : ℝ)^19 ≤ 1000001)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl ⊢
    linarith [Real.log_two_gt_d9]
  · norm_num only [Nat.cast_ofNat]
    linarith [log2_bounds.1, log3_bounds.2]
  · norm_num only [Nat.cast_ofNat]
    linarith [log2_bounds.2, log3_bounds.1]

end CollatzConjecture.ValleyScalarBarrier

#print axioms CollatzConjecture.ValleyScalarBarrier.twelve_valley_scalar_witness
