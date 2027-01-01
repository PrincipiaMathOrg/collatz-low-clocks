import Collatz.Community.Ledger.EPeakDcThresholdsExt228

-- [lean-e] dc sign thresholds m=1968..1975 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt228; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt246

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1968 : epeakE 5339 1968 < (1 + (8 / 3) * (2 / 3) ^ 1968) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5339) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5339) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5339 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1967) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1968) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1969) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1968) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1968 {s : ℕ} (hs : 5339 ≤ s) :
    epeakE s 1968 < (1 + (8 / 3) * (2 / 3) ^ 1968) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1968

theorem dc_neg_of_ge_m1968 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1968)) / 16 + G / (64 * 3 ^ 1968))
        + epeakE s 1968)
    (hs : 5339 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1968


theorem threshold_m1969 : epeakE 5342 1969 < (1 + (8 / 3) * (2 / 3) ^ 1969) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5342) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5342) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5342 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1968) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1969) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1970) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1969) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1969 {s : ℕ} (hs : 5342 ≤ s) :
    epeakE s 1969 < (1 + (8 / 3) * (2 / 3) ^ 1969) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1969

theorem dc_neg_of_ge_m1969 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1969)) / 16 + G / (64 * 3 ^ 1969))
        + epeakE s 1969)
    (hs : 5342 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1969


theorem threshold_m1970 : epeakE 5345 1970 < (1 + (8 / 3) * (2 / 3) ^ 1970) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5345) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5345) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5345 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1969) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1970) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1971) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1970) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1970 {s : ℕ} (hs : 5345 ≤ s) :
    epeakE s 1970 < (1 + (8 / 3) * (2 / 3) ^ 1970) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1970

theorem dc_neg_of_ge_m1970 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1970)) / 16 + G / (64 * 3 ^ 1970))
        + epeakE s 1970)
    (hs : 5345 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1970


theorem threshold_m1971 : epeakE 5347 1971 < (1 + (8 / 3) * (2 / 3) ^ 1971) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5347) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5347) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5347 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1970) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1971) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1972) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1971) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1971 {s : ℕ} (hs : 5347 ≤ s) :
    epeakE s 1971 < (1 + (8 / 3) * (2 / 3) ^ 1971) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1971

theorem dc_neg_of_ge_m1971 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1971)) / 16 + G / (64 * 3 ^ 1971))
        + epeakE s 1971)
    (hs : 5347 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1971


theorem threshold_m1972 : epeakE 5350 1972 < (1 + (8 / 3) * (2 / 3) ^ 1972) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5350) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5350) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5350 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1971) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1972) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1973) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1972) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1972 {s : ℕ} (hs : 5350 ≤ s) :
    epeakE s 1972 < (1 + (8 / 3) * (2 / 3) ^ 1972) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1972

theorem dc_neg_of_ge_m1972 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1972)) / 16 + G / (64 * 3 ^ 1972))
        + epeakE s 1972)
    (hs : 5350 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1972


theorem threshold_m1973 : epeakE 5353 1973 < (1 + (8 / 3) * (2 / 3) ^ 1973) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5353) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5353) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5353 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1972) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1973) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1974) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1973) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1973 {s : ℕ} (hs : 5353 ≤ s) :
    epeakE s 1973 < (1 + (8 / 3) * (2 / 3) ^ 1973) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1973

theorem dc_neg_of_ge_m1973 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1973)) / 16 + G / (64 * 3 ^ 1973))
        + epeakE s 1973)
    (hs : 5353 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1973


theorem threshold_m1974 : epeakE 5355 1974 < (1 + (8 / 3) * (2 / 3) ^ 1974) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5355) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5355) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5355 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1973) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1974) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1975) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1974) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1974 {s : ℕ} (hs : 5355 ≤ s) :
    epeakE s 1974 < (1 + (8 / 3) * (2 / 3) ^ 1974) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1974

theorem dc_neg_of_ge_m1974 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1974)) / 16 + G / (64 * 3 ^ 1974))
        + epeakE s 1974)
    (hs : 5355 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1974


theorem threshold_m1975 : epeakE 5358 1975 < (1 + (8 / 3) * (2 / 3) ^ 1975) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5358) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5358) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5358 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1974) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1975) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1976) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1975) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1975 {s : ℕ} (hs : 5358 ≤ s) :
    epeakE s 1975 < (1 + (8 / 3) * (2 / 3) ^ 1975) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1975

theorem dc_neg_of_ge_m1975 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1975)) / 16 + G / (64 * 3 ^ 1975))
        + epeakE s 1975)
    (hs : 5358 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1975


end CollatzConjecture.EPeakDcThresholdsExt246
