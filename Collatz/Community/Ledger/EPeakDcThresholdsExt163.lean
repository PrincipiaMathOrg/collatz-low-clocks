import Collatz.Community.Ledger.EPeakDcThresholdsExt140

/- [lean-e] dc sign thresholds m=1304..1311 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt140; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt163

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1304 : epeakE 3540 1304 < (1 + (8 / 3) * (2 / 3) ^ 1304) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3540) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3540) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3540 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1303) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1304) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1305) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1304) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1304 {s : ℕ} (hs : 3540 ≤ s) :
    epeakE s 1304 < (1 + (8 / 3) * (2 / 3) ^ 1304) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1304

theorem dc_neg_of_ge_m1304 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1304)) / 16 + G / (64 * 3 ^ 1304))
        + epeakE s 1304)
    (hs : 3540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1304

theorem threshold_m1305 : epeakE 3543 1305 < (1 + (8 / 3) * (2 / 3) ^ 1305) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3543) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3543) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3543 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1304) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1305) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1306) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1305) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1305 {s : ℕ} (hs : 3543 ≤ s) :
    epeakE s 1305 < (1 + (8 / 3) * (2 / 3) ^ 1305) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1305

theorem dc_neg_of_ge_m1305 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1305)) / 16 + G / (64 * 3 ^ 1305))
        + epeakE s 1305)
    (hs : 3543 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1305

theorem threshold_m1306 : epeakE 3546 1306 < (1 + (8 / 3) * (2 / 3) ^ 1306) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3546) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3546) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3546 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1305) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1306) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1307) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1306) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1306 {s : ℕ} (hs : 3546 ≤ s) :
    epeakE s 1306 < (1 + (8 / 3) * (2 / 3) ^ 1306) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1306

theorem dc_neg_of_ge_m1306 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1306)) / 16 + G / (64 * 3 ^ 1306))
        + epeakE s 1306)
    (hs : 3546 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1306

theorem threshold_m1307 : epeakE 3548 1307 < (1 + (8 / 3) * (2 / 3) ^ 1307) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3548) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3548) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3548 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1306) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1307) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1308) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1307) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1307 {s : ℕ} (hs : 3548 ≤ s) :
    epeakE s 1307 < (1 + (8 / 3) * (2 / 3) ^ 1307) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1307

theorem dc_neg_of_ge_m1307 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1307)) / 16 + G / (64 * 3 ^ 1307))
        + epeakE s 1307)
    (hs : 3548 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1307

theorem threshold_m1308 : epeakE 3551 1308 < (1 + (8 / 3) * (2 / 3) ^ 1308) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3551) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3551) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3551 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1307) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1308) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1309) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1308) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1308 {s : ℕ} (hs : 3551 ≤ s) :
    epeakE s 1308 < (1 + (8 / 3) * (2 / 3) ^ 1308) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1308

theorem dc_neg_of_ge_m1308 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1308)) / 16 + G / (64 * 3 ^ 1308))
        + epeakE s 1308)
    (hs : 3551 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1308

theorem threshold_m1309 : epeakE 3554 1309 < (1 + (8 / 3) * (2 / 3) ^ 1309) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3554) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3554) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3554 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1308) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1309) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1310) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1309) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1309 {s : ℕ} (hs : 3554 ≤ s) :
    epeakE s 1309 < (1 + (8 / 3) * (2 / 3) ^ 1309) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1309

theorem dc_neg_of_ge_m1309 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1309)) / 16 + G / (64 * 3 ^ 1309))
        + epeakE s 1309)
    (hs : 3554 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1309

theorem threshold_m1310 : epeakE 3556 1310 < (1 + (8 / 3) * (2 / 3) ^ 1310) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3556) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3556) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3556 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1309) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1310) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1311) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1310) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1310 {s : ℕ} (hs : 3556 ≤ s) :
    epeakE s 1310 < (1 + (8 / 3) * (2 / 3) ^ 1310) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1310

theorem dc_neg_of_ge_m1310 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1310)) / 16 + G / (64 * 3 ^ 1310))
        + epeakE s 1310)
    (hs : 3556 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1310

theorem threshold_m1311 : epeakE 3559 1311 < (1 + (8 / 3) * (2 / 3) ^ 1311) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3559) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3559) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3559 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1310) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1311) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1312) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1311) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1311 {s : ℕ} (hs : 3559 ≤ s) :
    epeakE s 1311 < (1 + (8 / 3) * (2 / 3) ^ 1311) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1311

theorem dc_neg_of_ge_m1311 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1311)) / 16 + G / (64 * 3 ^ 1311))
        + epeakE s 1311)
    (hs : 3559 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1311

end CollatzConjecture.EPeakDcThresholdsExt163
