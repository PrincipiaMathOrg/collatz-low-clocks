import Collatz.Community.Ledger.EPeakDcScaledAsymptotic

/- [lean-e] PREP do-not-submit until EPeakDcScaledAsymptotic lands:
sign thresholds m=9..15, sharpened s1 table of n-dd495559c2.
Exact-verified in Python Fractions before drafting.  Identification
of dc with actual E_peak objects NOT established.  Collatz not
proved. -/

namespace CollatzConjecture.EPeakDcThresholdsExt

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)

theorem threshold_m9 : epeakE 32 9 < (1 + (8 / 3) * (2 / 3) ^ 9) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m10 : epeakE 35 10 < (1 + (8 / 3) * (2 / 3) ^ 10) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m11 : epeakE 37 11 < (1 + (8 / 3) * (2 / 3) ^ 11) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m12 : epeakE 40 12 < (1 + (8 / 3) * (2 / 3) ^ 12) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m13 : epeakE 42 13 < (1 + (8 / 3) * (2 / 3) ^ 13) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m14 : epeakE 45 14 < (1 + (8 / 3) * (2 / 3) ^ 14) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m15 : epeakE 48 15 < (1 + (8 / 3) * (2 / 3) ^ 15) / 16 := by
  rw [epeakE]; norm_num

/-- `E(s, m)` is antitone in `s`, so a threshold at `s1` gives the
sign conclusion for every `s >= s1` (with the sandwich hypotheses). -/
theorem epeakE_succ_le (s m : ℕ) : epeakE (s + 1) m ≤ epeakE s m := by
  rw [epeakE, epeakE]
  have h1 : (0 : ℝ) ≤ (108 / 125) ^ s := by positivity
  have h2 : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
  have h3 : (0 : ℝ) ≤ 2 ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2) := by positivity
  have e1 : (108 / 125 : ℝ) ^ (s + 1) = (108 / 125) * (108 / 125) ^ s := by
    rw [pow_succ]; ring
  have e2 : (2 / 3 : ℝ) ^ (s + 1) = (2 / 3) * (2 / 3) ^ s := by
    rw [pow_succ]; ring
  have e3 : (2 : ℝ) ^ (s + 1 + 2) = 2 * 2 ^ (s + 2) := by
    rw [show s + 1 + 2 = (s + 2) + 1 from rfl, pow_succ]; ring
  rw [e1, e2, e3]
  have hcoef : (0 : ℝ) ≤ (189 / 20) * 2 ^ (m - 1) + (5 / 6) * 3 ^ m := by
    positivity
  have e4 : (2 : ℝ) ^ (m - 1) * 3 ^ (m + 1) / (2 * 2 ^ (s + 2))
      = (1 / 2) * (2 ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2)) := by ring
  rw [e4]
  have t1 : (0 : ℝ) ≤ 695 / 416 * (17 / 125) * (108 / 125) ^ s := by positivity
  have t2 : (0 : ℝ) ≤ ((189 / 20) * 2 ^ (m - 1) + (5 / 6) * 3 ^ m) * (1 / 3) * (2 / 3) ^ s := by
    positivity
  linarith [t1, t2, h3]


end CollatzConjecture.EPeakDcThresholdsExt
