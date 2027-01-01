import Mathlib
import Collatz.Community.Ledger.ConventionInvariance

/-!
Sign, sensitivity, and bounds companion to `ConventionInvariance.lean`
(lean-bc8b6de09dba, landed 63ef1c004a6b4068b024f8c909dbe78c).
Abstract finite weighted-average algebra over `ℚ` only.
Consumer: mig105 pricing convention pin. No Collatz-specific claim.
-/

namespace ConventionInvarianceSign

open Finset ConventionInvariance

/-- Exact sensitivity of the gap to the convention intercept `a`:
raising `a` by `δ` lowers the gap by exactly `δ / b`. -/
theorem gap_sub_gap {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a₁ a₂ b : ℚ) (hb : b ≠ 0) (hW : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * (sel i - a₂ - b * d i)) / b / (∑ i ∈ s, w i)
      - (∑ i ∈ s, w i * (sel i - a₁ - b * d i)) / b / (∑ i ∈ s, w i)
      = -(a₂ - a₁) / b := by
  rw [residual_sum, residual_sum]
  field_simp
  ring

/-- For positive slope and total weight, the gap is positive exactly
when the weighted residual is. -/
theorem gap_pos_iff {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b : ℚ) (hb : 0 < b) (hW : 0 < (∑ i ∈ s, w i)) :
    0 < (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i)
      ↔ 0 < (∑ i ∈ s, w i * (sel i - a - b * d i)) := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have : (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hle hb.le) hW.le
    linarith
  · intro h
    exact div_pos (div_pos h hb) hW

/-- For positive slope and total weight, the gap is negative exactly
when the weighted residual is. -/
theorem gap_neg_iff {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a b : ℚ) (hb : 0 < b) (hW : 0 < (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i) < 0
      ↔ (∑ i ∈ s, w i * (sel i - a - b * d i)) < 0 := by
  constructor
  · intro h
    by_contra hge
    push_neg at hge
    have : 0 ≤ (∑ i ∈ s, w i * (sel i - a - b * d i)) / b / (∑ i ∈ s, w i) :=
      div_nonneg (div_nonneg hge hb.le) hW.le
    linarith
  · intro h
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hb) hW

/-- The gap is antitone in the convention intercept for positive
slope. -/
theorem gap_antitone_a {ι : Type*} (s : Finset ι) (w sel d : ι → ℚ)
    (a₁ a₂ b : ℚ) (hb : 0 < b) (hW : (∑ i ∈ s, w i) ≠ 0)
    (ha : a₁ ≤ a₂) :
    (∑ i ∈ s, w i * (sel i - a₂ - b * d i)) / b / (∑ i ∈ s, w i)
      ≤ (∑ i ∈ s, w i * (sel i - a₁ - b * d i)) / b / (∑ i ∈ s, w i) := by
  have h := gap_sub_gap s w sel d a₁ a₂ b hb.ne' hW
  have hle : -(a₂ - a₁) / b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  linarith

/-- Weighted-mean ceiling: nonnegative weights, positive total, and a
pointwise bound bound the mean. -/
theorem weighted_mean_le {ι : Type*} (s : Finset ι) (w sel : ι → ℚ)
    (M : ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < (∑ i ∈ s, w i))
    (hsel : ∀ i ∈ s, sel i ≤ M) :
    (∑ i ∈ s, w i * sel i) / (∑ i ∈ s, w i) ≤ M := by
  rw [div_le_iff₀ hW]
  calc (∑ i ∈ s, w i * sel i) ≤ ∑ i ∈ s, w i * M :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hsel i hi) (hw i hi)
    _ = M * (∑ i ∈ s, w i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm (w i) M

/-- Weighted-mean floor, dual to the ceiling. -/
theorem le_weighted_mean {ι : Type*} (s : Finset ι) (w sel : ι → ℚ)
    (m : ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < (∑ i ∈ s, w i))
    (hsel : ∀ i ∈ s, m ≤ sel i) :
    m ≤ (∑ i ∈ s, w i * sel i) / (∑ i ∈ s, w i) := by
  rw [le_div_iff₀ hW]
  calc m * (∑ i ∈ s, w i) = ∑ i ∈ s, w i * m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm m (w i)
    _ ≤ ∑ i ∈ s, w i * sel i :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hsel i hi) (hw i hi)

end ConventionInvarianceSign
