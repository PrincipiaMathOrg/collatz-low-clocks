import Collatz.Ledger.ShortcutEndpointPrefixScore

/-! # A common shortcut state and the remaining endpoint score -/

namespace CollatzConjecture

open Finset Function

private theorem shortcutIterate_then (t m x : ℕ) :
    shortcutStep^[t + m] x = shortcutStep^[m] (shortcutStep^[t] x) := by
  rw [Nat.add_comm, iterate_add_apply]

/-- After `t` steps the local score is multiplied by the inverse linear
coefficient of the elapsed parity word. -/
theorem shortcutEndpointScore_add (t m x : ℕ) :
    shortcutEndpointScore (t + m) x =
      ((2 : ℝ) ^ t / (3 : ℝ) ^ shortcutOddCount t x) *
        shortcutEndpointScore m (shortcutStep^[t] x) := by
  unfold shortcutEndpointScore
  rw [shortcutIterate_then, shortcutOddCount_add, pow_add (2 : ℝ),
    pow_add (3 : ℝ), div_mul_div_comm]
  ring

private theorem shortcutEndpointScore_initial_le (m n : ℕ) :
    (n : ℝ) ≤ shortcutEndpointScore m n := by
  have hzero : shortcutEndpointScore 0 n = n := by simp [shortcutEndpointScore, shortcutOddCount]
  rw [← hzero]
  exact shortcutEndpointScore_mono n (Nat.zero_le m)

/-- An integer comparison suffices to compare the inverse linear coefficients
of two elapsed words. -/
theorem shortcutEndpointMultiplier_le_iff (r s u v : ℕ) :
    (2 : ℝ) ^ s / (3 : ℝ) ^ shortcutOddCount s v ≤
      (2 : ℝ) ^ r / (3 : ℝ) ^ shortcutOddCount r u ↔
      2 ^ s * 3 ^ shortcutOddCount r u ≤ 2 ^ r * 3 ^ shortcutOddCount s v := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- When the clocks differ, the score order after a common suffix is the
order of the inverse linear coefficients of the incoming words. -/
theorem shortcutEndpointScore_le_of_common_hit {r s L u v : ℕ}
    (hstate : shortcutStep^[r] u = shortcutStep^[s] v)
    (hmult : (2 : ℝ) ^ s / (3 : ℝ) ^ shortcutOddCount s v ≤
      (2 : ℝ) ^ r / (3 : ℝ) ^ shortcutOddCount r u) :
    shortcutEndpointScore (s + L) v ≤ shortcutEndpointScore (r + L) u := by
  rw [shortcutEndpointScore_add, shortcutEndpointScore_add, hstate]
  exact mul_le_mul_of_nonneg_right hmult (by unfold shortcutEndpointScore; positivity)

/-- A common suffix transfers the rare cutoff to the incoming word with
smaller inverse linear coefficient, at its own clock. -/
theorem shortcut_smallEndpoint_of_common_hit_multiplier_le {r s L u v X : ℕ}
    (hstate : shortcutStep^[r] u = shortcutStep^[s] v)
    (hmult : (2 : ℝ) ^ s / (3 : ℝ) ^ shortcutOddCount s v ≤
      (2 : ℝ) ^ r / (3 : ℝ) ^ shortcutOddCount r u)
    (htest : 2 ^ (r + L) * shortcutStep^[r + L] u ≤ 3 ^ shortcutOddCount (r + L) u * X) :
    2 ^ (s + L) * shortcutStep^[s + L] v ≤ 3 ^ shortcutOddCount (s + L) v * X := by
  apply (shortcutEndpointScore_le_iff (s + L) v X).1
  exact (shortcutEndpointScore_le_of_common_hit hstate hmult).trans
    ((shortcutEndpointScore_le_iff (r + L) u X).2 htest)

/-- A larger start with smaller inverse linear coefficient rules out the
rare cutoff even when its clock differs. -/
theorem shortcut_not_smallEndpoint_of_large_common_hit {r s L u v X : ℕ}
    (hstate : shortcutStep^[r] u = shortcutStep^[s] v)
    (hmult : (2 : ℝ) ^ s / (3 : ℝ) ^ shortcutOddCount s v ≤
      (2 : ℝ) ^ r / (3 : ℝ) ^ shortcutOddCount r u) (hv : X < v) :
    ¬ (2 ^ (r + L) * shortcutStep^[r + L] u ≤ 3 ^ shortcutOddCount (r + L) u * X) := by
  intro htest
  have htest' := shortcut_smallEndpoint_of_common_hit_multiplier_le hstate hmult htest
  have hbound := (shortcutEndpointScore_initial_le (s + L) v).trans
    ((shortcutEndpointScore_le_iff (s + L) v X).2 htest')
  exact (Nat.not_le_of_gt hv) (by exact_mod_cast hbound)

/-- A common state and odd count at elapsed clock `t` determine the exact
later score, regardless of the order of steps in the incoming words. -/
theorem shortcutEndpointScore_eq_of_same_clock_hit {t m x y : ℕ} (htm : t ≤ m)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hcount : shortcutOddCount t x = shortcutOddCount t y) :
    shortcutEndpointScore m x = shortcutEndpointScore m y := by
  rw [← Nat.add_sub_of_le htm, shortcutEndpointScore_add, shortcutEndpointScore_add,
    hstate, hcount]

/-- The same profile passes the integer rare test at exactly the same later
horizons and cutoff values. -/
theorem shortcut_smallEndpoint_iff_of_same_clock_hit {t m x y X : ℕ} (htm : t ≤ m)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hcount : shortcutOddCount t x = shortcutOddCount t y) :
    2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X ↔
      2 ^ m * shortcutStep^[m] y ≤ 3 ^ shortcutOddCount m y * X := by
  rw [← shortcutEndpointScore_le_iff, ← shortcutEndpointScore_le_iff,
    shortcutEndpointScore_eq_of_same_clock_hit htm hstate hcount]

/-- Every start in a common profile is retained by the endpoint test when
its representative passes. Otherwise the filter is empty. -/
theorem shortcut_filter_smallEndpoints_of_same_clock_hit {t m x X : ℕ} (htm : t ≤ m)
    (starts : Finset ℕ)
    (hprofile : ∀ y ∈ starts, shortcutStep^[t] y = shortcutStep^[t] x ∧
      shortcutOddCount t y = shortcutOddCount t x) :
    starts.filter (fun y => 2 ^ m * shortcutStep^[m] y ≤ 3 ^ shortcutOddCount m y * X) =
      if 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X then starts else ∅ := by
  ext y
  by_cases hy : y ∈ starts
  · have h := hprofile y hy
    have htest := shortcut_smallEndpoint_iff_of_same_clock_hit (X := X) htm h.1 h.2
    by_cases hx : 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X
    · simp [hy, hx, htest.mpr hx]
    · simp [hy, hx, mt htest.mp hx]
  · by_cases hx : 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X <;>
      simp [hy, hx]

/-- If two words with equal total odd counts have already met at an earlier
common clock, those earlier prefixes also have equal odd counts. -/
theorem shortcutOddCount_eq_at_earlier_same_clock_hit {t m x y : ℕ} (htm : t ≤ m)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hcount : shortcutOddCount m x = shortcutOddCount m y) :
    shortcutOddCount t x = shortcutOddCount t y := by
  rw [← Nat.add_sub_of_le htm, shortcutOddCount_add, shortcutOddCount_add, hstate] at hcount
  exact Nat.add_right_cancel hcount

/-- At a common state, increasing the elapsed number of odd inputs can only
improve the chance of meeting the endpoint cutoff. -/
theorem shortcut_smallEndpoint_of_same_clock_hit_oddCount_le {t m x y X : ℕ} (htm : t ≤ m)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hcount : shortcutOddCount t x ≤ shortcutOddCount t y)
    (htest : 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X) :
    2 ^ m * shortcutStep^[m] y ≤ 3 ^ shortcutOddCount m y * X := by
  have hstate' : shortcutStep^[m] x = shortcutStep^[m] y := by
    rw [← Nat.add_sub_of_le htm, shortcutIterate_then, shortcutIterate_then, hstate]
  have hcount' : shortcutOddCount m x ≤ shortcutOddCount m y := by
    rw [← Nat.add_sub_of_le htm, shortcutOddCount_add, shortcutOddCount_add, hstate]
    exact Nat.add_le_add_right hcount _
  rw [← hstate']
  exact htest.trans (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide) hcount'))

/-- An actual start larger than the budget excludes another start if both
meet at the same clock and the larger start has at least as many odd inputs. -/
theorem shortcut_not_smallEndpoint_of_large_same_clock_hit {t m x y X : ℕ} (htm : t ≤ m)
    (hstate : shortcutStep^[t] x = shortcutStep^[t] y)
    (hcount : shortcutOddCount t x ≤ shortcutOddCount t y) (hy : X < y) :
    ¬ (2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X) := by
  intro htest
  have htest' := shortcut_smallEndpoint_of_same_clock_hit_oddCount_le htm hstate hcount htest
  have hbound := (shortcutEndpointScore_initial_le m y).trans
    ((shortcutEndpointScore_le_iff m y X).2 htest')
  exact (Nat.not_le_of_gt hy) (by exact_mod_cast hbound)

end CollatzConjecture
