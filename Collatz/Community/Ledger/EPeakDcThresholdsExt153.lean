import Collatz.Community.Ledger.EPeakDcThresholdsExt146

-- dc thresholds, importing landed Ext146. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt153

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1224 : epeakE 3323 1224 < (1 + (8 / 3) * (2 / 3) ^ 1224) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3323) = ((((108 / 125 : ℝ))) ^ 128) ^ 25 * (((108 / 125 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3323) = ((((2 / 3 : ℝ))) ^ 128) ^ 25 * (((2 / 3 : ℝ))) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3323 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1223) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1224) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1225) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1224) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1224 {s : ℕ} (hs : 3323 ≤ s) :
    epeakE s 1224 < (1 + (8 / 3) * (2 / 3) ^ 1224) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1224
theorem dc_neg_of_ge_m1224 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1224)) / 16 + G / (64 * 3 ^ 1224)) + epeakE s 1224)
    (hs : 3323 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1224


theorem threshold_m1225 : epeakE 3326 1225 < (1 + (8 / 3) * (2 / 3) ^ 1225) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3326) = ((((108 / 125 : ℝ))) ^ 128) ^ 25 * (((108 / 125 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3326) = ((((2 / 3 : ℝ))) ^ 128) ^ 25 * (((2 / 3 : ℝ))) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3326 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1224) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1225) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1226) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1225) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1225 {s : ℕ} (hs : 3326 ≤ s) :
    epeakE s 1225 < (1 + (8 / 3) * (2 / 3) ^ 1225) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1225
theorem dc_neg_of_ge_m1225 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1225)) / 16 + G / (64 * 3 ^ 1225)) + epeakE s 1225)
    (hs : 3326 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1225


theorem threshold_m1226 : epeakE 3329 1226 < (1 + (8 / 3) * (2 / 3) ^ 1226) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3329) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3329) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3329 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1225) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1226) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1227) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1226) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1226 {s : ℕ} (hs : 3329 ≤ s) :
    epeakE s 1226 < (1 + (8 / 3) * (2 / 3) ^ 1226) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1226
theorem dc_neg_of_ge_m1226 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1226)) / 16 + G / (64 * 3 ^ 1226)) + epeakE s 1226)
    (hs : 3329 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1226


theorem threshold_m1227 : epeakE 3331 1227 < (1 + (8 / 3) * (2 / 3) ^ 1227) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3331) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3331) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3331 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1226) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1227) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1228) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1227) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1227 {s : ℕ} (hs : 3331 ≤ s) :
    epeakE s 1227 < (1 + (8 / 3) * (2 / 3) ^ 1227) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1227
theorem dc_neg_of_ge_m1227 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1227)) / 16 + G / (64 * 3 ^ 1227)) + epeakE s 1227)
    (hs : 3331 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1227


theorem threshold_m1228 : epeakE 3334 1228 < (1 + (8 / 3) * (2 / 3) ^ 1228) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3334) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3334) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3334 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1227) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1228) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1229) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1228) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1228 {s : ℕ} (hs : 3334 ≤ s) :
    epeakE s 1228 < (1 + (8 / 3) * (2 / 3) ^ 1228) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1228
theorem dc_neg_of_ge_m1228 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1228)) / 16 + G / (64 * 3 ^ 1228)) + epeakE s 1228)
    (hs : 3334 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1228


theorem threshold_m1229 : epeakE 3337 1229 < (1 + (8 / 3) * (2 / 3) ^ 1229) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3337) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3337) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3337 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1228) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1229) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1230) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1229) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1229 {s : ℕ} (hs : 3337 ≤ s) :
    epeakE s 1229 < (1 + (8 / 3) * (2 / 3) ^ 1229) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1229
theorem dc_neg_of_ge_m1229 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1229)) / 16 + G / (64 * 3 ^ 1229)) + epeakE s 1229)
    (hs : 3337 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1229


theorem threshold_m1230 : epeakE 3340 1230 < (1 + (8 / 3) * (2 / 3) ^ 1230) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3340) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3340) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3340 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1229) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1230) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1231) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1230) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1230 {s : ℕ} (hs : 3340 ≤ s) :
    epeakE s 1230 < (1 + (8 / 3) * (2 / 3) ^ 1230) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1230
theorem dc_neg_of_ge_m1230 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1230)) / 16 + G / (64 * 3 ^ 1230)) + epeakE s 1230)
    (hs : 3340 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1230


theorem threshold_m1231 : epeakE 3342 1231 < (1 + (8 / 3) * (2 / 3) ^ 1231) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3342) = ((((108 / 125 : ℝ))) ^ 128) ^ 26 * (((108 / 125 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3342) = ((((2 / 3 : ℝ))) ^ 128) ^ 26 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3342 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1230) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1231) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1232) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1231) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1231 {s : ℕ} (hs : 3342 ≤ s) :
    epeakE s 1231 < (1 + (8 / 3) * (2 / 3) ^ 1231) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1231
theorem dc_neg_of_ge_m1231 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1231)) / 16 + G / (64 * 3 ^ 1231)) + epeakE s 1231)
    (hs : 3342 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1231


end CollatzConjecture.EPeakDcThresholdsExt153
