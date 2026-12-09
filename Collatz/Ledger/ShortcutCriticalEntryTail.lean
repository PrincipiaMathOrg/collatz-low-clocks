import Collatz.Ledger.ShortcutCriticalEntry

/-! # Uniform height control of first critical entries -/

namespace CollatzConjecture

open Function

/-- A high prefix of an escaping orbit has a uniform correction bound,
independent of the start and length. -/
theorem shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower {n k a : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hlow : ∀ j < k, 2^a ≤ shortcutStep^[j] n) :
    (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤
      300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a := by
  have hs := shortcutReciprocalSum_le_of_dyadicCounts hn
    (C := 3 * (99 / 50 : ℝ)^10) (q := 99 / 50)
    (by positivity) (by norm_num) (by norm_num) (k := k) (a := a)
    (shortcutOrbit_dyadicCount_le_of_oddCountTail
      (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le k)
    hlow
  calc
    _ ≤ ∑ j ∈ Finset.range k, 1 / (shortcutStep^[j] n : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hpos : (0 : ℝ) < shortcutStep^[j] n := by
        exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).trans_le (hlow j (Finset.mem_range.mp hj))
      exact (shortcutLogCorrection_le _).trans
        (div_le_div_of_nonneg_left zero_le_one hpos (by linarith))
    _ ≤ _ := by
      norm_num [div_eq_mul_inv] at hs ⊢
      linarith

/-- An actual height is its coefficient prediction times the accumulated positive
logarithmic correction. -/
theorem shortcutHeight_eq_coefficient_mul_exp {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (shortcutStep^[j] n : ℝ) = (n : ℝ) *
      ((3 : ℝ)^shortcutOddCount j n / (2 : ℝ)^j) *
      Real.exp (∑ i ∈ Finset.range j, shortcutLogCorrection (shortcutStep^[i] n)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz : 0 < (shortcutStep^[j] n : ℝ) := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    rw [← hi]
    exact_mod_cast iterate_collatzStep_pos hn i
  let s : ℝ := (3 : ℝ)^shortcutOddCount j n / (2 : ℝ)^j
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog : Real.log s = shortcutParityDrift j n := by
    simp [s, shortcutParityDrift, shortcutSlope_eq_three_pow,
      Real.log_div (by positivity : (3 : ℝ)^shortcutOddCount j n ≠ 0)
        (by positivity : (2 : ℝ)^j ≠ 0), Real.log_pow]
  have he := congrArg Real.exp (log_shortcutIterate_eq_parityDrift_add_correction hn j)
  simpa only [Real.exp_add, ← hlog, Real.exp_log hz, Real.exp_log hnR, Real.exp_log hs] using he

/-- Reaching even one critical state implies escape. -/
theorem hasUnboundedOrbit_of_shortcutFirstCriticalEntry {n y : ℕ} (hn : 0 < n)
    (he : ShortcutFirstCriticalEntry y n) : HasUnboundedOrbit n := by
  obtain ⟨t, ht, hy, _⟩ := he
  apply (hasUnboundedOrbit_iff_criticalShortcutPrefixes hn).2
  intro H
  refine ⟨t, ?_⟩
  rw [ht]
  intro j _
  by_cases hj : j = 0
  · simp [hj, shortcutSlope]
  · by_contra! hs
    have hpos : (0 : ℝ) < shortcutSlope j y := by
      rw [shortcutSlope_eq_three_pow, Nat.cast_pow]
      positivity
    have hb : (shortcutSlope j y : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast hs.le
    have hl := Real.log_le_log hpos hb
    rw [Real.log_pow] at hl
    have hd := hy.2 j (Nat.pos_of_ne_zero hj)
    unfold shortcutParityDrift at hd
    linarith

/-- A first critical entry on a high trajectory controls the height at every
time, with a correction that decays geometrically with the dyadic cutoff. -/
theorem log_shortcutHeight_lower_of_firstCriticalEntry_of_dyadicLower {n y a : ℕ}
    (hn : 0 < n) (he : ShortcutFirstCriticalEntry y n)
    (hlow : ∀ j, 2^a ≤ shortcutStep^[j] n) (i : ℕ) :
    Real.log (y : ℝ) - 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a ≤
      Real.log (shortcutStep^[i] n : ℝ) :=
  log_shortcutHeight_lower_of_firstCriticalEntry hn he
    (fun _k => shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hn
      (hasUnboundedOrbit_of_shortcutFirstCriticalEntry hn he) (fun j _ => hlow j)) i

/-- One avoidance event controls all sufficiently high first-entry labels
at once, on each finite positive sample. -/
theorem positiveStartsFraction_highFirstEntries_le_avoidsLow {Y R a : ℕ} (hYpos : 0 < Y)
    (hscale : Real.log ((2 : ℝ)^a) + 300 * (99 / 50 : ℝ)^10 ≤ Real.log (Y : ℝ))
    (hgap : Real.log (R : ℝ) + 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a <
      Real.log (Y : ℝ))
    (N : ℕ) :
    positiveStartsFraction (fun n => 0 < n ∧ ∃ y ≥ Y, ShortcutFirstCriticalEntry y n) N ≤
      positiveStartsFraction (fun n => ∀ i, R < shortcutStep^[i] n) N := by
  apply positiveStartsFraction_mono _ N
  rintro n ⟨hn, y, hY, he⟩ i
  have hpos (j : ℕ) : 0 < shortcutStep^[j] n := by
    obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate j n
    exact hk ▸ iterate_collatzStep_pos hn k
  have hYlog := Real.log_le_log (by exact_mod_cast hYpos : (0 : ℝ) < Y)
    (by exact_mod_cast hY : (Y : ℝ) ≤ y)
  have hlow (j : ℕ) : 2^a ≤ shortcutStep^[j] n := by
    by_contra! hlt
    have hlog := log_shortcutHeight_lower_of_firstCriticalEntry_of_dyadicLower hn he
      (a := 0) (fun l => by simpa using Nat.succ_le_of_lt (hpos l)) j
    simp only [pow_zero, mul_one] at hlog
    have hsmall := Real.log_lt_log (by exact_mod_cast hpos j)
      (by exact_mod_cast hlt : (shortcutStep^[j] n : ℝ) < (2 : ℝ)^a)
    linarith
  have hlog := log_shortcutHeight_lower_of_firstCriticalEntry_of_dyadicLower hn he hlow i
  by_contra! hle
  have hile := Real.log_le_log (by exact_mod_cast hpos i)
    (by exact_mod_cast hle : (shortcutStep^[i] n : ℝ) ≤ R)
  linarith

end CollatzConjecture
