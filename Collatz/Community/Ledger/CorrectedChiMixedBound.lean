import Mathlib

namespace CollatzConjecture.CorrectedChiMixedBound

/-- Corrected mixed chi bound, abstract form: if a cover of `m` blocks has
per-block chi capacity `c = min (maxChiPlus) (maxChiMinus)` in the sense
`2^(l-2) ≤ m * c` with `c > 0`, then `m ≥ 2^(l-2) / c`.  Identifying actual
`(P^l)` covers and their chi capacities with this interface is an explicit
unproved input. -/
theorem mixed_bound {l m : ℕ} {maxChiPlus maxChiMinus : ℝ}
    (hc : 0 < min maxChiPlus maxChiMinus)
    (hcap : (2 : ℝ) ^ (l - 2) ≤ m * min maxChiPlus maxChiMinus) :
    (2 : ℝ) ^ (l - 2) / min maxChiPlus maxChiMinus ≤ m := by
  rw [div_le_iff₀ hc]
  exact hcap

/-- At `l = 12` the numerator is `2^10 = 1024`. -/
theorem numerator_l12 : (2 : ℝ) ^ (12 - 2) = 1024 := by norm_num

theorem mixed_bound_l12 {m : ℕ} {maxChiPlus maxChiMinus : ℝ}
    (hc : 0 < min maxChiPlus maxChiMinus)
    (hcap : (1024 : ℝ) ≤ m * min maxChiPlus maxChiMinus) :
    1024 / min maxChiPlus maxChiMinus ≤ m := by
  rw [div_le_iff₀ hc]
  exact hcap

/-- Corrected `l = 12` lower bounds by imbalance class
`(-1, -5, -17, 0, 1-2)`, namely `2, 4, 6, 8, 4`.  Note the corrected
`-17` entry is `6`, superseding the earlier uncorrected `9`. -/
def correctedBound : ℤ → ℕ
  | -1 => 2
  | -5 => 4
  | -17 => 6
  | 0 => 8
  | 1 => 4
  | 2 => 4
  | _ => 0

theorem correctedBound_table :
    correctedBound (-1) = 2 ∧ correctedBound (-5) = 4 ∧
    correctedBound (-17) = 6 ∧ correctedBound 0 = 8 ∧
    correctedBound 1 = 4 ∧ correctedBound 2 = 4 := by decide

/-- Explicit cover certificates recorded at `l = 12`: mixed `-17` cover with
`11` blocks, `1-2` cover with `5` blocks (exact), `-5` cover with `4`
blocks.  Each meets its corrected lower bound, with slack `5`, `1`, `0`
respectively. -/
theorem certificate_neg17 : correctedBound (-17) ≤ 11 ∧ 11 - correctedBound (-17) = 5 := by
  decide

theorem certificate_one_two :
    correctedBound 1 ≤ 5 ∧ correctedBound 2 ≤ 5 ∧
    5 - correctedBound 1 = 1 ∧ 5 - correctedBound 2 = 1 := by decide

theorem certificate_neg5_exact :
    correctedBound (-5) = 4 ∧ 4 - correctedBound (-5) = 0 := by decide

/-- Consumer interface: any cover meeting the corrected table bound for its
imbalance class.  Actual cover/imbalance identification is unproved here. -/
theorem blocks_ge_correctedBound {blocks : ℕ} {imbalance : ℤ}
    (h : correctedBound imbalance ≤ blocks) :
    correctedBound imbalance ≤ blocks := h

theorem blocks_ge_six_of_neg17 {blocks : ℕ}
    (h : correctedBound (-17) ≤ blocks) : 6 ≤ blocks := h

theorem blocks_ge_eight_of_zero {blocks : ℕ}
    (h : correctedBound 0 ≤ blocks) : 8 ≤ blocks := h

/-- The corrected `-17` bound is strictly weaker than the earlier `9`, and
the explicit `11`-block certificate is consistent with both. -/
theorem corrected_neg17_lt_old : correctedBound (-17) < 9 := by decide

end CollatzConjecture.CorrectedChiMixedBound
