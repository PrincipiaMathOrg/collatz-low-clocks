import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Defs

/-!
# Separation of the nine pairs of tail intervals

`lowerIntervals` and `upperIntervals` are the three lower and three upper closed rational intervals
of `scaled_prefix_bounds` in `CHECKED.json`
(SHA-256 `44884ee0a3f758d2a41cf6cd50d6a02ce60bbddc31d60c4c24654342a8532993`), each as the pair of
its endpoints.

* `gap_le_abs`: for every lower interval, every upper interval and all rationals `L`, `U` inside
  them, `|3708 - L + U| ≥ 2636729653407 / 2147483648`.
* `no_match`: for every natural `h ≥ 29` such `L`, `U` never satisfy
  `|3708 - L + U| ≤ 387033068511 / 2 ^ h`.
* `gap_attained`: the upper endpoint of the second lower interval and the lower endpoint of the
  third upper interval attain the bound, so (`gap_sharp`) no larger bound holds.
-/

namespace CollatzConjecture.HeightOneInverseWordGap

/-- The three lower closed intervals, as (lower endpoint, upper endpoint). -/
def lowerIntervals : List (ℚ × ℚ) :=
  [(27518821983 / 4194304, 4894981547841 / 536870912),
   (36691769205 / 16777216, 5326855541217 / 2147483648),
   (12230589735 / 16777216, 3682165476321 / 4294967296)]

/-- The three upper closed intervals, as (lower endpoint, upper endpoint). -/
def upperIntervals : List (ℚ × ℚ) :=
  [(12582909 / 4194304, 442575526113 / 34359738368),
   (16777215 / 16777216, 370741709025 / 34359738368),
   (5592405 / 16777216, 391878605025 / 137438953472)]

/-- The separation of the nine pairs. -/
def gap : ℚ := 2636729653407 / 2147483648

/-- One pair of intervals: the discrepancy is at least `g` in absolute value as soon as the
interval of values `3708 - L + U` lies on one side of `±g`. -/
theorem abs_ge_of_box {a b c d g L U : ℚ} (lowerL : a ≤ L) (upperL : L ≤ b) (lowerU : c ≤ U)
    (upperU : U ≤ d) (side : g ≤ 3708 - b + c ∨ 3708 - a + d ≤ -g) : g ≤ |3708 - L + U| := by
  rcases side with pos | neg
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

/-- Every pair of intervals is separated by `gap`. -/
theorem gap_le_abs {I J : ℚ × ℚ} (lower : I ∈ lowerIntervals) (upper : J ∈ upperIntervals)
    {L U : ℚ} (lowerL : I.1 ≤ L) (upperL : L ≤ I.2) (lowerU : J.1 ≤ U) (upperU : U ≤ J.2) :
    gap ≤ |3708 - L + U| := by
  simp only [lowerIntervals, upperIntervals, List.mem_cons, List.not_mem_nil, or_false] at lower upper
  rcases lower with rfl | rfl | rfl <;> rcases upper with rfl | rfl | rfl <;>
    exact abs_ge_of_box lowerL upperL lowerU upperU (by norm_num [gap])

/-- The registered discrepancy bound at `h ≥ 29` is below the gap. -/
theorem bound_lt_gap {h : ℕ} (late : 29 ≤ h) : (387033068511 : ℚ) / 2 ^ h < gap := by
  have power : (2 : ℚ) ^ 29 ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) late
  have step : (387033068511 : ℚ) / 2 ^ h ≤ 387033068511 / 2 ^ 29 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) power
  exact lt_of_le_of_lt step (by norm_num [gap])

/-- For `h ≥ 29` no pair of tails meets the registered discrepancy bound. -/
theorem no_match {I J : ℚ × ℚ} (lower : I ∈ lowerIntervals) (upper : J ∈ upperIntervals)
    {L U : ℚ} (lowerL : I.1 ≤ L) (upperL : L ≤ I.2) (lowerU : J.1 ≤ U) (upperU : U ≤ J.2)
    {h : ℕ} (late : 29 ≤ h) : ¬ |3708 - L + U| ≤ 387033068511 / 2 ^ h := fun close =>
  absurd (lt_of_le_of_lt (le_trans (gap_le_abs lower upper lowerL upperL lowerU upperU) close)
    (bound_lt_gap late)) (lt_irrefl _)

/-- The corner attaining the bound: the top of the second lower interval and the bottom of the
third upper interval. -/
theorem gap_attained :
    ((36691769205 / 16777216, 5326855541217 / 2147483648) : ℚ × ℚ) ∈ lowerIntervals ∧
    ((5592405 / 16777216, 391878605025 / 137438953472) : ℚ × ℚ) ∈ upperIntervals ∧
    |3708 - (5326855541217 / 2147483648 : ℚ) + 5592405 / 16777216| = gap := by
  refine ⟨by simp [lowerIntervals], by simp [upperIntervals], ?_⟩
  rw [abs_of_nonneg (by norm_num)]
  norm_num [gap]

/-- The bound is sharp: no bound larger than `gap` holds on all nine pairs; in particular
`gap + 1` fails. -/
theorem gap_sharp {g : ℚ} (larger : gap < g) :
    ¬ ∀ I ∈ lowerIntervals, ∀ J ∈ upperIntervals, ∀ L U : ℚ,
      I.1 ≤ L → L ≤ I.2 → J.1 ≤ U → U ≤ J.2 → g ≤ |3708 - L + U| := fun all => by
  obtain ⟨lower, upper, value⟩ := gap_attained
  have := all _ lower _ upper (5326855541217 / 2147483648) (5592405 / 16777216)
    (by norm_num) le_rfl le_rfl (by norm_num)
  rw [value] at this
  exact absurd this (not_le.mpr larger)

#print axioms gap_le_abs
#print axioms no_match
#print axioms gap_attained
#print axioms gap_sharp

end CollatzConjecture.HeightOneInverseWordGap
