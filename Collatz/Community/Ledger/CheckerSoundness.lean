import Mathlib.Tactic

namespace CollatzConjecture.CheckerSoundness

/-- First-payment leaf sum over the seven depths `18, …, 24`:
    `S = ∑ i in range 7, 2^(7-i) * L (18+i)`. First-ness of the
    leaves `L` is an external identification, not asserted here;
    non-first counting would inflate `S` and break soundness. -/
def leafSum (L : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range 7, 2 ^ (7 - i) * L (18 + i)

/-- Checker equivalence: under the explicit first-payment
    recurrence `S + R25 = 128 * R18`, the rate inequality
    `17 * R25 ≤ 13 * R18` is equivalent to the checker form
    `2163 * R18 ≤ 17 * S`. Pure integer algebra:
    `17 * S - 2163 * R18 = 13 * R18 - 17 * R25`. -/
theorem rate_iff_checker (R18 R25 S : ℤ)
    (hrec : S + R25 = 128 * R18) :
    17 * R25 ≤ 13 * R18 ↔ 2163 * R18 ≤ 17 * S := by
  constructor <;> intro h <;> linarith

/-- Same equivalence with `S` unfolded to the seven-depth
    first-payment leaf sum, recurrence as explicit hypothesis. -/
theorem rate_iff_leafSum (R18 R25 : ℤ) (L : ℕ → ℤ)
    (hrec : leafSum L + R25 = 128 * R18) :
    17 * R25 ≤ 13 * R18 ↔ 2163 * R18 ≤ 17 * leafSum L :=
  rate_iff_checker R18 R25 (leafSum L) hrec

/-- Soundness direction: a passing checker inequality plus the
    recurrence yields the rate inequality. No pointwise offspring
    bound is assumed (that bound is false in general). -/
theorem rate_of_checker (R18 R25 S : ℤ)
    (hrec : S + R25 = 128 * R18)
    (hcheck : 2163 * R18 ≤ 17 * S) :
    17 * R25 ≤ 13 * R18 :=
  (rate_iff_checker R18 R25 S hrec).mpr hcheck

/-- Sharpness regression: the constants are tight at the recorded
    sharp cell values `R25 = 26`, `R18 = 34`, where
    `17 * 26 = 442 = 13 * 34`. -/
theorem sharp_cell : 17 * 26 = 13 * 34 := by norm_num

end CollatzConjecture.CheckerSoundness
