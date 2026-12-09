import Collatz.Ledger.MatchedFirstHitClock

/-! # Source span at a common shortcut endpoint and gain -/

namespace CollatzConjecture

/-- Matching shortcut clocks and odd counts give equal exponentially
corrected source heights when the endpoints agree. -/
theorem matchedClock_corrected_source_eq
    {h n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hit : shortcutStep^[h] n = shortcutStep^[h] m)
    (count : shortcutOddCount h n = shortcutOddCount h m) :
    (n : ℝ) * Real.exp (matchedClockCorrection h n) =
      (m : ℝ) * Real.exp (matchedClockCorrection h m) := by
  have hnLog := log_shortcutIterate_eq_parityDrift_add_correction hn h
  have hmLog := log_shortcutIterate_eq_parityDrift_add_correction hm h
  have hDrift : shortcutParityDrift h n = shortcutParityDrift h m := by
    simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, count]
  change Real.log (shortcutStep^[h] n : ℝ) =
    Real.log (n : ℝ) + shortcutParityDrift h n + matchedClockCorrection h n at hnLog
  change Real.log (shortcutStep^[h] m : ℝ) =
    Real.log (m : ℝ) + shortcutParityDrift h m + matchedClockCorrection h m at hmLog
  rw [hit, hDrift] at hnLog
  have hlog : Real.log (n : ℝ) + matchedClockCorrection h n =
      Real.log (m : ℝ) + matchedClockCorrection h m := by linarith
  simpa only [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < n),
    Real.exp_log (by positivity : (0 : ℝ) < m)] using congrArg Real.exp hlog

private theorem source_sub_le_of_corrected_source_eq
    {n m X c d cap : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hmX : m ≤ X)
    (hc : 0 ≤ c) (hd : d ≤ cap) (hcap : 0 ≤ cap)
    (he : n * Real.exp c = m * Real.exp d) :
    n - m ≤ X * (Real.exp cap - 1) := by
  have hec : 1 ≤ Real.exp c := by simpa using Real.exp_le_exp.mpr hc
  have hecap : 1 ≤ Real.exp cap := by simpa using Real.exp_le_exp.mpr hcap
  have hn' : n ≤ n * Real.exp c := by
    simpa using mul_le_mul_of_nonneg_left hec hn
  have ht : m * Real.exp d ≤ m * Real.exp cap :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hm
  calc
    n - m ≤ m * (Real.exp cap - 1) := by rw [he] at hn'; linarith
    _ ≤ X * (Real.exp cap - 1) := mul_le_mul_of_nonneg_right hmX (sub_nonneg.mpr hecap)

/-- At a matched clock and endpoint, a uniform cap on both corrections
bounds the diameter of the source heights. -/
theorem matchedClock_source_span_le
    {X h n m : ℕ} {cap : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hnX : n ≤ X) (hmX : m ≤ X) (hcap : 0 ≤ cap)
    (hit : shortcutStep^[h] n = shortcutStep^[h] m)
    (count : shortcutOddCount h n = shortcutOddCount h m)
    (cn : matchedClockCorrection h n ≤ cap) (cm : matchedClockCorrection h m ≤ cap) :
    |(n : ℝ) - m| ≤ (X : ℝ) * (Real.exp cap - 1) := by
  have source_eq := matchedClock_corrected_source_eq hn hm hit count
  have cor_nonneg (j : ℕ) : 0 ≤ matchedClockCorrection h j :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  apply abs_le.mpr
  constructor
  · have hh := source_sub_le_of_corrected_source_eq (by positivity : (0 : ℝ) ≤ m)
      (by positivity : (0 : ℝ) ≤ n) (by exact_mod_cast hnX : (n : ℝ) ≤ X) (cor_nonneg m) cn hcap
      source_eq.symm
    linarith
  · exact source_sub_le_of_corrected_source_eq (by positivity) (by positivity)
      (by exact_mod_cast hmX) (cor_nonneg n) cm hcap source_eq

#print axioms matchedClock_corrected_source_eq
#print axioms matchedClock_source_span_le

end CollatzConjecture
