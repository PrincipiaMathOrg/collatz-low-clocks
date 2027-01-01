import Collatz.Community.Ledger.ShortcutBasics

/-!
# Power-window period-two lift

For `d j t = 7570 + 9 * 2^j * (2*t+1)` and every `j ≥ 87`, the `j`-th
shortcut iterate at level `j` equals the `(j-2)`-th iterate at level `j-2`
with `t` replaced by `3*t+1`, and likewise for the partner `9 * d j t - 1`.
This reduces power-window comparisons at levels `j ≥ 87` to levels 85 and 86.
The finite comparisons at levels `10..86` remain open; nothing here proves
StepOnS, noDivergentOrbit, or noNontrivialCycle.
-/

namespace CollatzConjecture
namespace PowerWindowPeriodTwoLift

open Function

/-- The power-window family. -/
def d (j t : ℕ) : ℕ := 7570 + 9 * 2 ^ j * (2 * t + 1)

set_option maxRecDepth 10000 in
theorem iterate85_7570 : shortcutStep^[85] 7570 = 2 := by decide
set_option maxRecDepth 10000 in
theorem oddCount85_7570 : shortcutOddCount 85 7570 = 46 := by decide
set_option maxRecDepth 10000 in
theorem oddCount87_7570 : shortcutOddCount 87 7570 = 47 := by decide

set_option maxRecDepth 10000 in
theorem iterate85_68129 : shortcutStep^[85] 68129 = 2 := by decide
set_option maxRecDepth 10000 in
theorem oddCount85_68129 : shortcutOddCount 85 68129 = 40 := by decide
set_option maxRecDepth 10000 in
theorem oddCount87_68129 : shortcutOddCount 87 68129 = 41 := by decide

/-- Once an orbit is at `2` at step 85 and its odd count grows by exactly one
from step 85 to step 87, both the value and the odd-count increment are
period-two from step 87 onward. -/
theorem period_two_of_base {c : ℕ} (h85 : shortcutStep^[85] c = 2)
    (hoc : shortcutOddCount 87 c = shortcutOddCount 85 c + 1)
    {j : ℕ} (hj : 87 ≤ j) :
    shortcutStep^[j] c = shortcutStep^[j - 2] c ∧
      shortcutOddCount j c = shortcutOddCount (j - 2) c + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 87 + m := ⟨j - 87, by omega⟩
  have h87 : shortcutStep^[87] c = 2 := by
    have h : shortcutStep^[87] c = shortcutStep^[2] (shortcutStep^[85] c) := by
      rw [← iterate_add_apply]
    rw [h, h85]
    decide
  have hsub : 87 + m - 2 = 85 + m := by omega
  rw [hsub]
  constructor
  · rw [add_comm 87 m, add_comm 85 m, iterate_add_apply, iterate_add_apply, h87, h85]
  · rw [shortcutOddCount_iterate_add 87 m c, shortcutOddCount_iterate_add 85 m c,
      h87, h85, hoc]
    omega

/-- The affine-shift computation shared by the two arms. -/
theorem lift_arm {c A j t : ℕ} (_hj : 87 ≤ j)
    (hper : shortcutStep^[j] c = shortcutStep^[j - 2] c ∧
      shortcutOddCount j c = shortcutOddCount (j - 2) c + 1) :
    shortcutStep^[j] (c + 2 ^ j * (A * (2 * t + 1))) =
      shortcutStep^[j - 2] (c + 2 ^ (j - 2) * (A * (2 * (3 * t + 1) + 1))) := by
  rw [shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul,
    hper.1, hper.2, pow_succ]
  ring

theorem d_eq (j t : ℕ) : d j t = 7570 + 2 ^ j * (9 * (2 * t + 1)) := by
  unfold d
  ring

theorem nine_d_sub_one_eq (j t : ℕ) :
    9 * d j t - 1 = 68129 + 2 ^ j * (81 * (2 * t + 1)) := by
  have h : 9 * d j t = 68130 + 2 ^ j * (81 * (2 * t + 1)) := by
    unfold d
    ring
  omega

/-- The period-two lift at every level `j ≥ 87`, for both arms. -/
theorem lift {j : ℕ} (hj : 87 ≤ j) (t : ℕ) :
    (shortcutStep^[j] (d j t) = shortcutStep^[j - 2] (d (j - 2) (3 * t + 1))) ∧
      (shortcutStep^[j] (9 * d j t - 1) =
        shortcutStep^[j - 2] (9 * d (j - 2) (3 * t + 1) - 1)) := by
  constructor
  · rw [d_eq, d_eq]
    exact lift_arm hj (period_two_of_base iterate85_7570
      (by rw [oddCount87_7570, oddCount85_7570]) hj)
  · rw [nine_d_sub_one_eq, nine_d_sub_one_eq]
    exact lift_arm hj (period_two_of_base iterate85_68129
      (by rw [oddCount87_68129, oddCount85_68129]) hj)

/-- Invariant-label form: agreement of a shortcut-invariant predicate on the
two arms at level `j ≥ 87` is equivalent to agreement at level `j - 2`. -/
theorem label_lift {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    {j : ℕ} (hj : 87 ≤ j) (t : ℕ) :
    (P (d j t) ↔ P (9 * d j t - 1)) ↔
      (P (d (j - 2) (3 * t + 1)) ↔ P (9 * d (j - 2) (3 * t + 1) - 1)) := by
  have h1 := invariantLabel_iterate hP j (d j t)
  have h2 := invariantLabel_iterate hP j (9 * d j t - 1)
  have h3 := invariantLabel_iterate hP (j - 2) (d (j - 2) (3 * t + 1))
  have h4 := invariantLabel_iterate hP (j - 2) (9 * d (j - 2) (3 * t + 1) - 1)
  rw [(lift hj t).1] at h1
  rw [(lift hj t).2] at h2
  tauto

end PowerWindowPeriodTwoLift
end CollatzConjecture
