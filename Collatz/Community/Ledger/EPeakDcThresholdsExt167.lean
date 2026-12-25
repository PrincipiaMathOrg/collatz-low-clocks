import Collatz.Community.Ledger.EPeakDcThresholdsExt154

-- [lean-e] dc sign thresholds m=1336..1343 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt154; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt167

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1336 : epeakE 3627 1336 < (1 + (8 / 3) * (2 / 3) ^ 1336) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3627) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3627) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3627 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1335) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1336) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1337) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1336) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1336 {s : ℕ} (hs : 3627 ≤ s) :
    epeakE s 1336 < (1 + (8 / 3) * (2 / 3) ^ 1336) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1336

theorem dc_neg_of_ge_m1336 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1336)) / 16 + G / (64 * 3 ^ 1336))
        + epeakE s 1336)
    (hs : 3627 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1336


theorem threshold_m1337 : epeakE 3630 1337 < (1 + (8 / 3) * (2 / 3) ^ 1337) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3630) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3630) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3630 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1336) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1337) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1338) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1337) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1337 {s : ℕ} (hs : 3630 ≤ s) :
    epeakE s 1337 < (1 + (8 / 3) * (2 / 3) ^ 1337) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1337

theorem dc_neg_of_ge_m1337 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1337)) / 16 + G / (64 * 3 ^ 1337))
        + epeakE s 1337)
    (hs : 3630 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1337


theorem threshold_m1338 : epeakE 3632 1338 < (1 + (8 / 3) * (2 / 3) ^ 1338) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3632) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3632) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3632 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1337) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1338) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1339) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1338) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1338 {s : ℕ} (hs : 3632 ≤ s) :
    epeakE s 1338 < (1 + (8 / 3) * (2 / 3) ^ 1338) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1338

theorem dc_neg_of_ge_m1338 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1338)) / 16 + G / (64 * 3 ^ 1338))
        + epeakE s 1338)
    (hs : 3632 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1338


theorem threshold_m1339 : epeakE 3635 1339 < (1 + (8 / 3) * (2 / 3) ^ 1339) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3635) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3635) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3635 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1338) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1339) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1340) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1339) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1339 {s : ℕ} (hs : 3635 ≤ s) :
    epeakE s 1339 < (1 + (8 / 3) * (2 / 3) ^ 1339) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1339

theorem dc_neg_of_ge_m1339 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1339)) / 16 + G / (64 * 3 ^ 1339))
        + epeakE s 1339)
    (hs : 3635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1339


theorem threshold_m1340 : epeakE 3638 1340 < (1 + (8 / 3) * (2 / 3) ^ 1340) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3638) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3638) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3638 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1339) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1340) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1341) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1340) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1340 {s : ℕ} (hs : 3638 ≤ s) :
    epeakE s 1340 < (1 + (8 / 3) * (2 / 3) ^ 1340) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1340

theorem dc_neg_of_ge_m1340 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1340)) / 16 + G / (64 * 3 ^ 1340))
        + epeakE s 1340)
    (hs : 3638 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1340


theorem threshold_m1341 : epeakE 3640 1341 < (1 + (8 / 3) * (2 / 3) ^ 1341) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3640) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3640) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3640 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1340) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1341) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1342) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1341) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1341 {s : ℕ} (hs : 3640 ≤ s) :
    epeakE s 1341 < (1 + (8 / 3) * (2 / 3) ^ 1341) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1341

theorem dc_neg_of_ge_m1341 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1341)) / 16 + G / (64 * 3 ^ 1341))
        + epeakE s 1341)
    (hs : 3640 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1341


theorem threshold_m1342 : epeakE 3643 1342 < (1 + (8 / 3) * (2 / 3) ^ 1342) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3643) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3643) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3643 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1341) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1342) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1343) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1342) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1342 {s : ℕ} (hs : 3643 ≤ s) :
    epeakE s 1342 < (1 + (8 / 3) * (2 / 3) ^ 1342) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1342

theorem dc_neg_of_ge_m1342 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1342)) / 16 + G / (64 * 3 ^ 1342))
        + epeakE s 1342)
    (hs : 3643 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1342


theorem threshold_m1343 : epeakE 3646 1343 < (1 + (8 / 3) * (2 / 3) ^ 1343) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3646) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3646) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3646 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1342) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1343) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1344) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1343) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1343 {s : ℕ} (hs : 3646 ≤ s) :
    epeakE s 1343 < (1 + (8 / 3) * (2 / 3) ^ 1343) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1343

theorem dc_neg_of_ge_m1343 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1343)) / 16 + G / (64 * 3 ^ 1343))
        + epeakE s 1343)
    (hs : 3646 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1343


end CollatzConjecture.EPeakDcThresholdsExt167
