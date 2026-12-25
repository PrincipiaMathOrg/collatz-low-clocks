import Mathlib
import Collatz.Community.Ledger.ShieldWaveletCore
import Collatz.Community.Ledger.ShieldWaveletSecondCore

/- Shield wavelet obstruction, iteration slice
(part lean-c89d22e225c7).

Third staged slice: iterating the phase constants cannot
certify contraction, and the phase-5 constant is the stronger
of the two stated obstructions.

* `492/481 > 17125245/16777216 > 1`: phase 5 dominates phase 11;
* iterates of either constant are unbounded, so no step count
  turns them into a contraction factor `<= 1`;
* envelope sum of squares is exact, and the envelope maximum
  `1` is attained (phases with `d = 0`), so sup-norm
  normalisation cannot shrink `E` below `1` at those phases;
* quantitative form at phase 5: any factor `kappa` dominating
  a value `>= 492/481` at norm at most one satisfies
  `kappa >= 492/481 > 1`.

NOT established here: operator `T`, spaces `X_k`, norm-one `F`
in every `X_k`, restricted sup-norm limit, `P2 T^r E` identity,
or any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletSharpCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSecondCore

/-- Phase 5 dominates phase 11 exactly. -/
theorem phase5_gt_phase11 :
    (17125245 : ℝ) / 16777216 < 492 / 481 := by norm_num

/-- Phase-11 iterates unbounded. -/
theorem phase11_iterates_unbounded (A : ℝ) :
    ∃ n : ℕ, A < (17125245 / 16777216 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A phase11_gt_one
  exact ⟨n, hn⟩

/-- Phase-5 iterates unbounded. -/
theorem phase5_iterates_unbounded (A : ℝ) :
    ∃ n : ℕ, A < (492 / 481 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A phase5_gt_one
  exact ⟨n, hn⟩

/-- Envelope sum of squares, exact. -/
theorem envelope_sum_sq :
    ((3 / 4 : ℝ) ^ 1) ^ 2 + ((3 / 4 : ℝ) ^ 2) ^ 2
      + ((3 / 4 : ℝ) ^ 3) ^ 2 + ((3 / 4 : ℝ) ^ 0) ^ 2
      + ((3 / 4 : ℝ) ^ 1) ^ 2 + ((3 / 4 : ℝ) ^ 0) ^ 2
    = 14825 / 4096 := by norm_num

/-- Envelope maximum `1` is attained at `d = 0` phases. -/
theorem envelope_max_attained :
    (3 / 4 : ℝ) ^ 0 = 1 ∧ ∀ d : ℕ, (3 / 4 : ℝ) ^ d ≤ (3 / 4) ^ 0 := by
  constructor
  · norm_num
  · intro d
    simp [(envelope_le_one d).2]

/-- Quantitative phase-5 contraction bound. -/
theorem phase5_contraction_factor_ge {TF normF kappa : ℝ}
    (hTF : (492 : ℝ) / 481 ≤ TF)
    (hnorm : normF ≤ 1) (hnorm0 : 0 ≤ normF)
    (hk : TF ≤ kappa * normF) :
    (492 : ℝ) / 481 ≤ kappa ∧ 1 < kappa := by
  have hkappa0 : 0 ≤ kappa := by
    by_contra hneg
    push_neg at hneg
    have hle0 : kappa * normF ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hnorm0
    have hc : (0 : ℝ) < 492 / 481 := by norm_num
    linarith
  have hle : kappa * normF ≤ kappa * 1 :=
    mul_le_mul_of_nonneg_left hnorm hkappa0
  constructor <;> linarith [hTF, hk, hle, phase5_gt_one]

/-- Sanity check: phase constants ordered above one. -/
theorem example_order :
    (1 : ℝ) < 17125245 / 16777216
      ∧ (17125245 : ℝ) / 16777216 < 492 / 481 :=
  ⟨phase11_gt_one, phase5_gt_phase11⟩

end CollatzConjecture.ShieldWaveletSharpCore
