import Collatz.Community.Ledger.EPeakDcThresholdsExt163

/- [lean-e] dc sign thresholds m=1376..1383 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt163; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt172

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1376 : epeakE 3735 1376 < (1 + (8 / 3) * (2 / 3) ^ 1376) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3735) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3735) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3735 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1375) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1376) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1377) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1376) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1376 {s : ℕ} (hs : 3735 ≤ s) :
    epeakE s 1376 < (1 + (8 / 3) * (2 / 3) ^ 1376) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1376

theorem dc_neg_of_ge_m1376 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1376)) / 16 + G / (64 * 3 ^ 1376))
        + epeakE s 1376)
    (hs : 3735 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1376

theorem threshold_m1377 : epeakE 3738 1377 < (1 + (8 / 3) * (2 / 3) ^ 1377) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3738) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3738) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3738 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1376) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1377) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1378) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1377) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1377 {s : ℕ} (hs : 3738 ≤ s) :
    epeakE s 1377 < (1 + (8 / 3) * (2 / 3) ^ 1377) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1377

theorem dc_neg_of_ge_m1377 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1377)) / 16 + G / (64 * 3 ^ 1377))
        + epeakE s 1377)
    (hs : 3738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1377

theorem threshold_m1378 : epeakE 3741 1378 < (1 + (8 / 3) * (2 / 3) ^ 1378) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3741) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3741) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3741 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1377) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1378) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1379) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1378) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1378 {s : ℕ} (hs : 3741 ≤ s) :
    epeakE s 1378 < (1 + (8 / 3) * (2 / 3) ^ 1378) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1378

theorem dc_neg_of_ge_m1378 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1378)) / 16 + G / (64 * 3 ^ 1378))
        + epeakE s 1378)
    (hs : 3741 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1378

theorem threshold_m1379 : epeakE 3743 1379 < (1 + (8 / 3) * (2 / 3) ^ 1379) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3743) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3743) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3743 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1378) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1379) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1380) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1379) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1379 {s : ℕ} (hs : 3743 ≤ s) :
    epeakE s 1379 < (1 + (8 / 3) * (2 / 3) ^ 1379) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1379

theorem dc_neg_of_ge_m1379 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1379)) / 16 + G / (64 * 3 ^ 1379))
        + epeakE s 1379)
    (hs : 3743 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1379

theorem threshold_m1380 : epeakE 3746 1380 < (1 + (8 / 3) * (2 / 3) ^ 1380) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3746) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3746) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3746 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1379) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1380) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1381) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1380) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1380 {s : ℕ} (hs : 3746 ≤ s) :
    epeakE s 1380 < (1 + (8 / 3) * (2 / 3) ^ 1380) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1380

theorem dc_neg_of_ge_m1380 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1380)) / 16 + G / (64 * 3 ^ 1380))
        + epeakE s 1380)
    (hs : 3746 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1380

theorem threshold_m1381 : epeakE 3749 1381 < (1 + (8 / 3) * (2 / 3) ^ 1381) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3749) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3749) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3749 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1380) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1381) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1382) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1381) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1381 {s : ℕ} (hs : 3749 ≤ s) :
    epeakE s 1381 < (1 + (8 / 3) * (2 / 3) ^ 1381) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1381

theorem dc_neg_of_ge_m1381 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1381)) / 16 + G / (64 * 3 ^ 1381))
        + epeakE s 1381)
    (hs : 3749 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1381

theorem threshold_m1382 : epeakE 3751 1382 < (1 + (8 / 3) * (2 / 3) ^ 1382) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3751) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3751) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3751 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1381) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1382) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1383) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1382) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1382 {s : ℕ} (hs : 3751 ≤ s) :
    epeakE s 1382 < (1 + (8 / 3) * (2 / 3) ^ 1382) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1382

theorem dc_neg_of_ge_m1382 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1382)) / 16 + G / (64 * 3 ^ 1382))
        + epeakE s 1382)
    (hs : 3751 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1382

theorem threshold_m1383 : epeakE 3754 1383 < (1 + (8 / 3) * (2 / 3) ^ 1383) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3754) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3754) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3754 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1382) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1383) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1384) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1383) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1383 {s : ℕ} (hs : 3754 ≤ s) :
    epeakE s 1383 < (1 + (8 / 3) * (2 / 3) ^ 1383) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1383

theorem dc_neg_of_ge_m1383 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1383)) / 16 + G / (64 * 3 ^ 1383))
        + epeakE s 1383)
    (hs : 3754 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1383

end CollatzConjecture.EPeakDcThresholdsExt172
