import Collatz.Community.Ledger.EPeakDcThresholdsExt248

/- [lean-e] dc sign thresholds m=2032..2039 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt254

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2032 : epeakE 5513 2032 < (1 + (8 / 3) * (2 / 3) ^ 2032) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5513) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5513) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5513 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2031) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2032) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2033) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2032) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2032 {s : ℕ} (hs : 5513 ≤ s) :
    epeakE s 2032 < (1 + (8 / 3) * (2 / 3) ^ 2032) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2032

theorem dc_neg_of_ge_m2032 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2032)) / 16 + G / (64 * 3 ^ 2032))
        + epeakE s 2032)
    (hs : 5513 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2032

theorem threshold_m2033 : epeakE 5515 2033 < (1 + (8 / 3) * (2 / 3) ^ 2033) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5515) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5515) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5515 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2032) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2033) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2034) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2033) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2033 {s : ℕ} (hs : 5515 ≤ s) :
    epeakE s 2033 < (1 + (8 / 3) * (2 / 3) ^ 2033) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2033

theorem dc_neg_of_ge_m2033 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2033)) / 16 + G / (64 * 3 ^ 2033))
        + epeakE s 2033)
    (hs : 5515 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2033

theorem threshold_m2034 : epeakE 5518 2034 < (1 + (8 / 3) * (2 / 3) ^ 2034) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5518) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5518) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5518 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2033) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2034) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2035) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2034) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2034 {s : ℕ} (hs : 5518 ≤ s) :
    epeakE s 2034 < (1 + (8 / 3) * (2 / 3) ^ 2034) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2034

theorem dc_neg_of_ge_m2034 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2034)) / 16 + G / (64 * 3 ^ 2034))
        + epeakE s 2034)
    (hs : 5518 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2034

theorem threshold_m2035 : epeakE 5521 2035 < (1 + (8 / 3) * (2 / 3) ^ 2035) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5521) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5521) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5521 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2034) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2035) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2036) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2035) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2035 {s : ℕ} (hs : 5521 ≤ s) :
    epeakE s 2035 < (1 + (8 / 3) * (2 / 3) ^ 2035) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2035

theorem dc_neg_of_ge_m2035 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2035)) / 16 + G / (64 * 3 ^ 2035))
        + epeakE s 2035)
    (hs : 5521 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2035

theorem threshold_m2036 : epeakE 5523 2036 < (1 + (8 / 3) * (2 / 3) ^ 2036) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5523) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5523) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5523 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2035) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2036) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2037) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2036) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2036 {s : ℕ} (hs : 5523 ≤ s) :
    epeakE s 2036 < (1 + (8 / 3) * (2 / 3) ^ 2036) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2036

theorem dc_neg_of_ge_m2036 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2036)) / 16 + G / (64 * 3 ^ 2036))
        + epeakE s 2036)
    (hs : 5523 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2036

theorem threshold_m2037 : epeakE 5526 2037 < (1 + (8 / 3) * (2 / 3) ^ 2037) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5526) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5526) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5526 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2036) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2037) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2038) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2037) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2037 {s : ℕ} (hs : 5526 ≤ s) :
    epeakE s 2037 < (1 + (8 / 3) * (2 / 3) ^ 2037) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2037

theorem dc_neg_of_ge_m2037 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2037)) / 16 + G / (64 * 3 ^ 2037))
        + epeakE s 2037)
    (hs : 5526 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2037

theorem threshold_m2038 : epeakE 5529 2038 < (1 + (8 / 3) * (2 / 3) ^ 2038) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5529) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5529) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5529 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2037) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2038) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2039) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2038) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2038 {s : ℕ} (hs : 5529 ≤ s) :
    epeakE s 2038 < (1 + (8 / 3) * (2 / 3) ^ 2038) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2038

theorem dc_neg_of_ge_m2038 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2038)) / 16 + G / (64 * 3 ^ 2038))
        + epeakE s 2038)
    (hs : 5529 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2038

theorem threshold_m2039 : epeakE 5532 2039 < (1 + (8 / 3) * (2 / 3) ^ 2039) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5532) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5532) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5532 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2038) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2039) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2040) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2039) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2039 {s : ℕ} (hs : 5532 ≤ s) :
    epeakE s 2039 < (1 + (8 / 3) * (2 / 3) ^ 2039) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2039

theorem dc_neg_of_ge_m2039 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2039)) / 16 + G / (64 * 3 ^ 2039))
        + epeakE s 2039)
    (hs : 5532 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2039

end CollatzConjecture.EPeakDcThresholdsExt254
