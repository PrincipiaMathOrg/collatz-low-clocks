import Mathlib
import Collatz.Community.Ledger.BALSurvivorBound
import Collatz.Community.Ledger.BALSurvivorUpper

/-!
# BAL survivor count: two-sided sandwich and reciprocal bounds
(lean-b statement hygiene follow-up to lean-59687c057114)

`BALSurvivorBound.W_lower` (lean-a66ca34076b5) and
`BALSurvivorUpper.W_upper` (lean-59687c057114) were landed as two
separate existential statements. Consumers of the BAL denominator
bound need them with a single pair of constants, and in reciprocal
form `1 / W H o`. This file records exactly that combination,
importing landed files only, no new analytic input:

(a) `W_two_sided`: there are `0 < c` and `0 < C` such that for
    every `H ≥ 1` and the least `o` with `2^H < 3^o`,
    `c * 2^(hH) / (H * sqrt H) ≤ W H o ≤ C * 2^(hH) / sqrt H`,
    where `h = binEntropy pLog / log 2`, `pLog = log 2 / log 3`.
(b) `inv_W_bounds`: with the same constants,
    `sqrt H / (C * 2^(hH)) ≤ 1 / W H o ≤ (H * sqrt H) / (c * 2^(hH))`.

Not claimed: sharp constants, the cycle-lemma factor `H` removed,
S cover / StepOnS, pointwise Q(B), callbacks, ChartAsk.
-/

namespace CollatzConjecture.BALTwoSided

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors
  CollatzConjecture.BALSurvivorBound CollatzConjecture.BALSurvivorUpper

/-- (a) Two-sided BAL survivor-count sandwich with one pair of
constants, at the least `o` with `2^H < 3^o`. -/
theorem W_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ,
      2 ^ H < 3 ^ o → (∀ m < o, ¬ 2 ^ H < 3 ^ m) →
      c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          (H * Real.sqrt H) ≤ (W H o : ℝ) ∧
      (W H o : ℝ) ≤ C * (2 : ℝ) ^
          (Real.binEntropy pLog / Real.log 2 * H) / Real.sqrt H := by
  obtain ⟨c, hc0, hc⟩ := W_lower
  obtain ⟨C, hC0, hC⟩ := W_upper
  exact ⟨c, C, hc0, hC0, fun H hH o hlt hmin =>
    ⟨hc H hH o hlt hmin, hC H hH o hlt hmin⟩⟩

/-- (b) Reciprocal form: bounds on `1 / W H o` with the same
constants, for use as a BAL denominator. -/
theorem inv_W_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ,
      2 ^ H < 3 ^ o → (∀ m < o, ¬ 2 ^ H < 3 ^ m) →
      Real.sqrt H / (C * (2 : ℝ) ^
            (Real.binEntropy pLog / Real.log 2 * H)) ≤
          1 / (W H o : ℝ) ∧
      1 / (W H o : ℝ) ≤ (H * Real.sqrt H) /
          (c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H)) := by
  obtain ⟨c, C, hc0, hC0, h⟩ := W_two_sided
  refine ⟨c, C, hc0, hC0, ?_⟩
  intro H hH o hlt hmin
  obtain ⟨hlo, hhi⟩ := h H hH o hlt hmin
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsqrt : (0 : ℝ) < Real.sqrt H := Real.sqrt_pos.mpr hHpos
  have hpow : (0 : ℝ) <
      (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) := by positivity
  have hWpos : (0 : ℝ) < (W H o : ℝ) := by
    have hpos : (0 : ℝ) < c * (2 : ℝ) ^
        (Real.binEntropy pLog / Real.log 2 * H) / (H * Real.sqrt H) := by
      positivity
    exact lt_of_lt_of_le hpos hlo
  constructor
  · -- sqrt H / (C * pow) = 1 / (C * pow / sqrt H) ≤ 1 / W
    have heq : Real.sqrt H / (C * (2 : ℝ) ^
          (Real.binEntropy pLog / Real.log 2 * H)) =
        1 / (C * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          Real.sqrt H) := by
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le hWpos hhi
  · -- 1 / W ≤ 1 / (c * pow / (H * sqrt H)) = (H * sqrt H) / (c * pow)
    have hlower_pos : (0 : ℝ) < c * (2 : ℝ) ^
        (Real.binEntropy pLog / Real.log 2 * H) / (H * Real.sqrt H) := by
      positivity
    have heq : (H * Real.sqrt H) /
          (c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H)) =
        1 / (c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          (H * Real.sqrt H)) := by
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le hlower_pos hlo

#print axioms W_two_sided
#print axioms inv_W_bounds

end CollatzConjecture.BALTwoSided
