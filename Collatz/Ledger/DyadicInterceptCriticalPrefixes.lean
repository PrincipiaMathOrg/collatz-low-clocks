import Collatz.Ledger.CriticalShortcutPrefixes
import Collatz.Community.Ledger.R2InterceptCriterion

/-! # Critical prefixes on the last departures reconstructed from an intercept -/

namespace CollatzConjecture

open Function

private theorem exists_positive_collatzIterate_eq_shortcutIterate {k : ℕ} (hk : 0 < k)
    (n : ℕ) : ∃ i > 0, collatzStep^[i] n = shortcutStep^[k] n := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
    let x := shortcutStep^[k] n
    have hstep : ∃ j > 0, collatzStep^[j] x = shortcutStep x := by
      by_cases he : Even x
      · exact ⟨1, by decide, by simp [collatzStep, shortcutStep, he]⟩
      · refine ⟨2, by decide, ?_⟩
        rw [shortcutStep, ite_eq_right he]
        exact iterate_collatzStep_of_odd_affine (k := 1) he (by
          rw [Nat.even_iff] at he
          norm_num
          omega)
    obtain ⟨j, hj, hstep⟩ := hstep
    refine ⟨j + i, by omega, ?_⟩
    rw [iterate_add_apply, hi, iterate_succ_apply']
    exact hstep

/-- An ordinary last departure is a shortcut suffix minimum. Its finite
critical-depth horizon depends only on its height. -/
theorem criticalShortcutPrefixes_of_ordinaryLastDeparture {y X H : ℕ}
    (hy : y ≤ X) (hfuture : ∀ k : ℕ, 0 < k → X < collatzStep^[k] y)
    (hH : H * 2 ^ H < 3 * y) : HasCriticalShortcutPrefixes H y := by
  intro h hh
  have hle : h * 2 ^ h ≤ H * 2 ^ H :=
    Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide) hh)
  apply two_pow_le_shortcutSlope_of_no_drop (by omega) _ (hle.trans_lt hH)
  intro j _
  by_cases hj : 0 < j
  · obtain ⟨i, hi, he⟩ := exists_positive_collatzIterate_eq_shortcutIterate hj y
    rw [← he]
    exact hy.trans (hfuture i hi).le
  · have hj₀ : j = 0 := by omega
    simp [hj₀]

namespace LeastShifted.R2

/-- Each allowed block has only one even input, after at least two odd inputs.
Even just after that halving its normalized slope is at least `9/8`. -/
theorem criticalShortcutPrefixes_of_parityBlock {d p x : ℕ}
    (hs : Shape d p) (hb : ParityBlock d p x) : HasCriticalShortcutPrefixes d x := by
  have hp : 2 ≤ p := by rcases hs with h | h <;> omega
  have hc (j : ℕ) (hj : j ≤ d) :
      shortcutOddCount j x + (if p < j then 1 else 0) = j := by
    induction j with
    | zero => simp [shortcutOddCount]
    | succ j ih =>
      have hprev := ih (by omega)
      have he := hb.1 j (by omega)
      rw [shortcutOddCount_add]
      have hletter : shortcutOddCount 1 (shortcutStep^[j] x) = if j = p then 0 else 1 := by
        simp [shortcutOddCount, he]
      rw [hletter]
      split_ifs at hprev ⊢ <;> omega
  intro h hh
  have hcount := hc h hh
  rw [shortcutSlope_eq_three_pow]
  by_cases hl : p < h
  · simp only [ite_eq_left hl] at hcount
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 3 ≤ h by omega)
    have hc' : shortcutOddCount h x = 2 + r := by omega
    rw [hc', hr, pow_add, pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) r)
  · simp only [ite_eq_right hl, Nat.add_zero] at hcount
    rw [hcount]
    exact Nat.pow_le_pow_left (by decide) h

/-- A complete passing clock already forces critical prefixes at every length
from each departure, because each finite concatenation has the property. -/
theorem ModularClock.criticalShortcutPrefixes {θ : ℝ} (C : ModularClock θ) (m H : ℕ) :
    HasCriticalShortcutPrefixes H (C.seed m - 1) := by
  have hall (h : ℕ) : ∀ i : ℕ, 2 ^ h ≤ shortcutSlope h (C.seed i - 1) := by
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      intro i
      have hs := C.shape i
      have hblock := criticalShortcutPrefixes_of_parityBlock hs (C.parity i)
      by_cases hle : h ≤ C.length i
      · exact hblock h hle
      · have hd : 0 < C.length i := by rcases hs with h | h <;> omega
        have heq : C.length i + (h - C.length i) = h := Nat.add_sub_of_le (by omega)
        have hnext := ih (h - C.length i) (by omega) (i + 1)
        calc
          2 ^ h = 2 ^ C.length i * 2 ^ (h - C.length i) := by rw [← pow_add, heq]
          _ ≤ shortcutSlope (C.length i) (C.seed i - 1) *
              shortcutSlope (h - C.length i) (shortcutStep^[C.length i] (C.seed i - 1)) :=
            Nat.mul_le_mul (hblock _ le_rfl) (by rw [C.step]; exact hnext)
          _ = shortcutSlope h (C.seed i - 1) := by
            simp only [shortcutSlope_eq_three_pow, ← pow_add, ← shortcutOddCount_add, heq]
  exact fun h _ => hall h m

/-- Applying the finite prefix bound to Kudeba's ordinary last-departure
reconstruction imposes the critical inequalities on the very same states. -/
theorem intercept_tests_criticalShortcutPrefixes_of_height
    (M : ℕ) (b : ℝ) (d p : ℕ → ℕ) (hM : 6 ≤ M)
    (ha : ∀ m, Allowed clockTheta (interceptPhase M b m) (d m) (p m))
    (ht : ∀ m, ModularTest (d m) (p m)
      ⌊dyadicHeight M m (interceptPhase M b m)⌋₊)
    (m H : ℕ) (hH : H * 2 ^ H < 3 * (⌊dyadicHeight M m (interceptPhase M b m)⌋₊ - 1)) :
    HasCriticalShortcutPrefixes H (⌊dyadicHeight M m (interceptPhase M b m)⌋₊ - 1) := by
  obtain ⟨hy, hfuture⟩ := intercept_tests_ordinary_last_departures M b d p hM ha ht m
  exact criticalShortcutPrefixes_of_ordinaryLastDeparture hy hfuture hH

/-- The critical-prefix tests hold automatically at every depth if the
canonical intercept passes every modular block test. -/
theorem intercept_tests_criticalShortcutPrefixes
    (M : ℕ) (b : ℝ) (d p : ℕ → ℕ)
    (ha : ∀ m, Allowed clockTheta (interceptPhase M b m) (d m) (p m))
    (ht : ∀ m, ModularTest (d m) (p m)
      ⌊dyadicHeight M m (interceptPhase M b m)⌋₊)
    (m H : ℕ) : HasCriticalShortcutPrefixes H (⌊dyadicHeight M m (interceptPhase M b m)⌋₊ - 1) :=
  ModularClock.criticalShortcutPrefixes
    (ModularClock.ofDyadicTests clockTheta M (interceptPhase M b) d p
      clockTheta_pos clockTheta_lt_third clockTheta_scale ha (interceptPhase_next M b) ht) m H

end LeastShifted.R2
end CollatzConjecture
