import Collatz.Community.Ledger.EPeakDcThresholdsExt241

-- dc thresholds, importing landed Ext241. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt255

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2040 : epeakE 5534 2040 < (1 + (8 / 3) * (2 / 3) ^ 2040) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5534) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5534) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5534 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2039) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2040) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2041) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2040) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2040 {s : ℕ} (hs : 5534 ≤ s) :
    epeakE s 2040 < (1 + (8 / 3) * (2 / 3) ^ 2040) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2040
theorem dc_neg_of_ge_m2040 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2040)) / 16 + G / (64 * 3 ^ 2040)) + epeakE s 2040)
    (hs : 5534 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2040


theorem threshold_m2041 : epeakE 5537 2041 < (1 + (8 / 3) * (2 / 3) ^ 2041) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5537) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5537) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5537 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2040) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2041) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2042) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2041) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2041 {s : ℕ} (hs : 5537 ≤ s) :
    epeakE s 2041 < (1 + (8 / 3) * (2 / 3) ^ 2041) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2041
theorem dc_neg_of_ge_m2041 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2041)) / 16 + G / (64 * 3 ^ 2041)) + epeakE s 2041)
    (hs : 5537 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2041


theorem threshold_m2042 : epeakE 5540 2042 < (1 + (8 / 3) * (2 / 3) ^ 2042) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5540) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5540) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5540 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2041) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2042) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2043) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2042) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2042 {s : ℕ} (hs : 5540 ≤ s) :
    epeakE s 2042 < (1 + (8 / 3) * (2 / 3) ^ 2042) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2042
theorem dc_neg_of_ge_m2042 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2042)) / 16 + G / (64 * 3 ^ 2042)) + epeakE s 2042)
    (hs : 5540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2042


theorem threshold_m2043 : epeakE 5542 2043 < (1 + (8 / 3) * (2 / 3) ^ 2043) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5542) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5542) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5542 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2042) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2043) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2044) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2043) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2043 {s : ℕ} (hs : 5542 ≤ s) :
    epeakE s 2043 < (1 + (8 / 3) * (2 / 3) ^ 2043) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2043
theorem dc_neg_of_ge_m2043 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2043)) / 16 + G / (64 * 3 ^ 2043)) + epeakE s 2043)
    (hs : 5542 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2043


theorem threshold_m2044 : epeakE 5545 2044 < (1 + (8 / 3) * (2 / 3) ^ 2044) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5545) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5545) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5545 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2043) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2044) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2045) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2044) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2044 {s : ℕ} (hs : 5545 ≤ s) :
    epeakE s 2044 < (1 + (8 / 3) * (2 / 3) ^ 2044) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2044
theorem dc_neg_of_ge_m2044 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2044)) / 16 + G / (64 * 3 ^ 2044)) + epeakE s 2044)
    (hs : 5545 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2044


theorem threshold_m2045 : epeakE 5548 2045 < (1 + (8 / 3) * (2 / 3) ^ 2045) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5548) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5548) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5548 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2044) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2045) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2046) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2045) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2045 {s : ℕ} (hs : 5548 ≤ s) :
    epeakE s 2045 < (1 + (8 / 3) * (2 / 3) ^ 2045) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2045
theorem dc_neg_of_ge_m2045 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2045)) / 16 + G / (64 * 3 ^ 2045)) + epeakE s 2045)
    (hs : 5548 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2045


theorem threshold_m2046 : epeakE 5551 2046 < (1 + (8 / 3) * (2 / 3) ^ 2046) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5551) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5551) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5551 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2045) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2046) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2047) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2046) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2046 {s : ℕ} (hs : 5551 ≤ s) :
    epeakE s 2046 < (1 + (8 / 3) * (2 / 3) ^ 2046) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2046
theorem dc_neg_of_ge_m2046 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2046)) / 16 + G / (64 * 3 ^ 2046)) + epeakE s 2046)
    (hs : 5551 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2046


theorem threshold_m2047 : epeakE 5553 2047 < (1 + (8 / 3) * (2 / 3) ^ 2047) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5553) = ((((108 / 125 : ℝ))) ^ 128) ^ 43 * (((108 / 125 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5553) = ((((2 / 3 : ℝ))) ^ 128) ^ 43 * (((2 / 3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5553 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2046) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2047) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2048) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2047) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2047 {s : ℕ} (hs : 5553 ≤ s) :
    epeakE s 2047 < (1 + (8 / 3) * (2 / 3) ^ 2047) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2047
theorem dc_neg_of_ge_m2047 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2047)) / 16 + G / (64 * 3 ^ 2047)) + epeakE s 2047)
    (hs : 5553 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2047


end CollatzConjecture.EPeakDcThresholdsExt255
