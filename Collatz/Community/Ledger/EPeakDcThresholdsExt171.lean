import Collatz.Community.Ledger.EPeakDcThresholdsExt150

-- [lean-e] dc sign thresholds m=1368..1375 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt150; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt171

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1368 : epeakE 3713 1368 < (1 + (8 / 3) * (2 / 3) ^ 1368) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3713) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3713) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3715) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1367) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1368) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1369) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1368) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1368 {s : ℕ} (hs : 3713 ≤ s) :
    epeakE s 1368 < (1 + (8 / 3) * (2 / 3) ^ 1368) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1368

theorem dc_neg_of_ge_m1368 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1368)) / 16 + G / (64 * 3 ^ 1368))
        + epeakE s 1368)
    (hs : 3713 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1368

theorem threshold_m1369 : epeakE 3716 1369 < (1 + (8 / 3) * (2 / 3) ^ 1369) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3716) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3716) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3718) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1368) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1369) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1370) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1369) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1369 {s : ℕ} (hs : 3716 ≤ s) :
    epeakE s 1369 < (1 + (8 / 3) * (2 / 3) ^ 1369) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1369

theorem dc_neg_of_ge_m1369 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1369)) / 16 + G / (64 * 3 ^ 1369))
        + epeakE s 1369)
    (hs : 3716 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1369

theorem threshold_m1370 : epeakE 3719 1370 < (1 + (8 / 3) * (2 / 3) ^ 1370) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3719) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3719) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3721) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1369) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1370) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1371) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1370) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1370 {s : ℕ} (hs : 3719 ≤ s) :
    epeakE s 1370 < (1 + (8 / 3) * (2 / 3) ^ 1370) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1370

theorem dc_neg_of_ge_m1370 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1370)) / 16 + G / (64 * 3 ^ 1370))
        + epeakE s 1370)
    (hs : 3719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1370

theorem threshold_m1371 : epeakE 3722 1371 < (1 + (8 / 3) * (2 / 3) ^ 1371) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3722) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3722) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3724) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1370) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1371) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1372) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1371) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1371 {s : ℕ} (hs : 3722 ≤ s) :
    epeakE s 1371 < (1 + (8 / 3) * (2 / 3) ^ 1371) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1371

theorem dc_neg_of_ge_m1371 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1371)) / 16 + G / (64 * 3 ^ 1371))
        + epeakE s 1371)
    (hs : 3722 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1371

theorem threshold_m1372 : epeakE 3724 1372 < (1 + (8 / 3) * (2 / 3) ^ 1372) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3724) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3724) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3726) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1371) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1372) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1373) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1372) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1372 {s : ℕ} (hs : 3724 ≤ s) :
    epeakE s 1372 < (1 + (8 / 3) * (2 / 3) ^ 1372) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1372

theorem dc_neg_of_ge_m1372 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1372)) / 16 + G / (64 * 3 ^ 1372))
        + epeakE s 1372)
    (hs : 3724 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1372

theorem threshold_m1373 : epeakE 3727 1373 < (1 + (8 / 3) * (2 / 3) ^ 1373) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3727) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3727) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3729) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1372) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1373) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1374) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1373) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1373 {s : ℕ} (hs : 3727 ≤ s) :
    epeakE s 1373 < (1 + (8 / 3) * (2 / 3) ^ 1373) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1373

theorem dc_neg_of_ge_m1373 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1373)) / 16 + G / (64 * 3 ^ 1373))
        + epeakE s 1373)
    (hs : 3727 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1373

theorem threshold_m1374 : epeakE 3730 1374 < (1 + (8 / 3) * (2 / 3) ^ 1374) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3730) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3730) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3732) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1373) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1374) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1375) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1374) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1374 {s : ℕ} (hs : 3730 ≤ s) :
    epeakE s 1374 < (1 + (8 / 3) * (2 / 3) ^ 1374) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1374

theorem dc_neg_of_ge_m1374 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1374)) / 16 + G / (64 * 3 ^ 1374))
        + epeakE s 1374)
    (hs : 3730 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1374

theorem threshold_m1375 : epeakE 3732 1375 < (1 + (8 / 3) * (2 / 3) ^ 1375) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3732) = (((108 / 125 : ℝ)) ^ 128) ^ 29 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3732) = (((2 / 3 : ℝ)) ^ 128) ^ 29 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3734) = (((2 : ℝ)) ^ 128) ^ 29 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1374) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1375) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1376) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1375) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1375 {s : ℕ} (hs : 3732 ≤ s) :
    epeakE s 1375 < (1 + (8 / 3) * (2 / 3) ^ 1375) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1375

theorem dc_neg_of_ge_m1375 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1375)) / 16 + G / (64 * 3 ^ 1375))
        + epeakE s 1375)
    (hs : 3732 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1375

end CollatzConjecture.EPeakDcThresholdsExt171
