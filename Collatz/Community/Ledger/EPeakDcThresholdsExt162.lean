import Collatz.Community.Ledger.EPeakDcThresholdsExt153

-- dc thresholds, importing landed Ext153. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt162

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1296 : epeakE 3518 1296 < (1 + (8 / 3) * (2 / 3) ^ 1296) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3518) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3518) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3518 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1295) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1296) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1297) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1296) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1296 {s : ℕ} (hs : 3518 ≤ s) :
    epeakE s 1296 < (1 + (8 / 3) * (2 / 3) ^ 1296) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1296
theorem dc_neg_of_ge_m1296 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1296)) / 16 + G / (64 * 3 ^ 1296)) + epeakE s 1296)
    (hs : 3518 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1296


theorem threshold_m1297 : epeakE 3521 1297 < (1 + (8 / 3) * (2 / 3) ^ 1297) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3521) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3521) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3521 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1296) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1297) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1298) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1297) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1297 {s : ℕ} (hs : 3521 ≤ s) :
    epeakE s 1297 < (1 + (8 / 3) * (2 / 3) ^ 1297) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1297
theorem dc_neg_of_ge_m1297 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1297)) / 16 + G / (64 * 3 ^ 1297)) + epeakE s 1297)
    (hs : 3521 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1297


theorem threshold_m1298 : epeakE 3524 1298 < (1 + (8 / 3) * (2 / 3) ^ 1298) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3524) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3524) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3524 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1297) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1298) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1299) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1298) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1298 {s : ℕ} (hs : 3524 ≤ s) :
    epeakE s 1298 < (1 + (8 / 3) * (2 / 3) ^ 1298) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1298
theorem dc_neg_of_ge_m1298 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1298)) / 16 + G / (64 * 3 ^ 1298)) + epeakE s 1298)
    (hs : 3524 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1298


theorem threshold_m1299 : epeakE 3527 1299 < (1 + (8 / 3) * (2 / 3) ^ 1299) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3527) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3527) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3527 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1298) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1299) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1300) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1299) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1299 {s : ℕ} (hs : 3527 ≤ s) :
    epeakE s 1299 < (1 + (8 / 3) * (2 / 3) ^ 1299) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1299
theorem dc_neg_of_ge_m1299 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1299)) / 16 + G / (64 * 3 ^ 1299)) + epeakE s 1299)
    (hs : 3527 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1299


theorem threshold_m1300 : epeakE 3529 1300 < (1 + (8 / 3) * (2 / 3) ^ 1300) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3529) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3529) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3529 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1299) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1300) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1301) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1300) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1300 {s : ℕ} (hs : 3529 ≤ s) :
    epeakE s 1300 < (1 + (8 / 3) * (2 / 3) ^ 1300) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1300
theorem dc_neg_of_ge_m1300 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1300)) / 16 + G / (64 * 3 ^ 1300)) + epeakE s 1300)
    (hs : 3529 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1300


theorem threshold_m1301 : epeakE 3532 1301 < (1 + (8 / 3) * (2 / 3) ^ 1301) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3532) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3532) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3532 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1300) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1301) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1302) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1301) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1301 {s : ℕ} (hs : 3532 ≤ s) :
    epeakE s 1301 < (1 + (8 / 3) * (2 / 3) ^ 1301) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1301
theorem dc_neg_of_ge_m1301 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1301)) / 16 + G / (64 * 3 ^ 1301)) + epeakE s 1301)
    (hs : 3532 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1301


theorem threshold_m1302 : epeakE 3535 1302 < (1 + (8 / 3) * (2 / 3) ^ 1302) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3535) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3535) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3535 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1301) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1302) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1303) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1302) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1302 {s : ℕ} (hs : 3535 ≤ s) :
    epeakE s 1302 < (1 + (8 / 3) * (2 / 3) ^ 1302) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1302
theorem dc_neg_of_ge_m1302 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1302)) / 16 + G / (64 * 3 ^ 1302)) + epeakE s 1302)
    (hs : 3535 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1302


theorem threshold_m1303 : epeakE 3537 1303 < (1 + (8 / 3) * (2 / 3) ^ 1303) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3537) = ((((108 / 125 : ℝ))) ^ 128) ^ 27 * (((108 / 125 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3537) = ((((2 / 3 : ℝ))) ^ 128) ^ 27 * (((2 / 3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3537 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1302) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1303) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1304) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1303) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1303 {s : ℕ} (hs : 3537 ≤ s) :
    epeakE s 1303 < (1 + (8 / 3) * (2 / 3) ^ 1303) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1303
theorem dc_neg_of_ge_m1303 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1303)) / 16 + G / (64 * 3 ^ 1303)) + epeakE s 1303)
    (hs : 3537 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1303


end CollatzConjecture.EPeakDcThresholdsExt162
