import Collatz.Community.Ledger.EPeakDcThresholdsExt155

/- [lean-e] dc sign thresholds m=1288..1295 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext156-160 held unlanded at claim time, imports landed Ext155 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt161

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1288 : epeakE 3497 1288 < (1 + (8 / 3) * (2 / 3) ^ 1288) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3497) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3497) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3497 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1287) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1288) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1289) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1288) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1288 {s : ℕ} (hs : 3497 ≤ s) :
    epeakE s 1288 < (1 + (8 / 3) * (2 / 3) ^ 1288) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1288

theorem dc_neg_of_ge_m1288 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1288)) / 16 + G / (64 * 3 ^ 1288))
        + epeakE s 1288)
    (hs : 3497 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1288

theorem threshold_m1289 : epeakE 3499 1289 < (1 + (8 / 3) * (2 / 3) ^ 1289) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3499) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3499) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3499 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1288) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1289) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1290) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1289) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1289 {s : ℕ} (hs : 3499 ≤ s) :
    epeakE s 1289 < (1 + (8 / 3) * (2 / 3) ^ 1289) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1289

theorem dc_neg_of_ge_m1289 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1289)) / 16 + G / (64 * 3 ^ 1289))
        + epeakE s 1289)
    (hs : 3499 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1289

theorem threshold_m1290 : epeakE 3502 1290 < (1 + (8 / 3) * (2 / 3) ^ 1290) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3502) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3502) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3502 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1289) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1290) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1291) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1290) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1290 {s : ℕ} (hs : 3502 ≤ s) :
    epeakE s 1290 < (1 + (8 / 3) * (2 / 3) ^ 1290) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1290

theorem dc_neg_of_ge_m1290 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1290)) / 16 + G / (64 * 3 ^ 1290))
        + epeakE s 1290)
    (hs : 3502 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1290

theorem threshold_m1291 : epeakE 3505 1291 < (1 + (8 / 3) * (2 / 3) ^ 1291) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3505) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3505) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3505 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1290) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1291) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1292) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1291) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1291 {s : ℕ} (hs : 3505 ≤ s) :
    epeakE s 1291 < (1 + (8 / 3) * (2 / 3) ^ 1291) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1291

theorem dc_neg_of_ge_m1291 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1291)) / 16 + G / (64 * 3 ^ 1291))
        + epeakE s 1291)
    (hs : 3505 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1291

theorem threshold_m1292 : epeakE 3508 1292 < (1 + (8 / 3) * (2 / 3) ^ 1292) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3508) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3508) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3508 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1291) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1292) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1293) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1292) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1292 {s : ℕ} (hs : 3508 ≤ s) :
    epeakE s 1292 < (1 + (8 / 3) * (2 / 3) ^ 1292) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1292

theorem dc_neg_of_ge_m1292 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1292)) / 16 + G / (64 * 3 ^ 1292))
        + epeakE s 1292)
    (hs : 3508 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1292

theorem threshold_m1293 : epeakE 3510 1293 < (1 + (8 / 3) * (2 / 3) ^ 1293) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3510) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3510) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3510 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1292) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1293) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1294) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1293) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1293 {s : ℕ} (hs : 3510 ≤ s) :
    epeakE s 1293 < (1 + (8 / 3) * (2 / 3) ^ 1293) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1293

theorem dc_neg_of_ge_m1293 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1293)) / 16 + G / (64 * 3 ^ 1293))
        + epeakE s 1293)
    (hs : 3510 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1293

theorem threshold_m1294 : epeakE 3513 1294 < (1 + (8 / 3) * (2 / 3) ^ 1294) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3513) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3513) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3513 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1293) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1294) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1295) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1294) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1294 {s : ℕ} (hs : 3513 ≤ s) :
    epeakE s 1294 < (1 + (8 / 3) * (2 / 3) ^ 1294) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1294

theorem dc_neg_of_ge_m1294 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1294)) / 16 + G / (64 * 3 ^ 1294))
        + epeakE s 1294)
    (hs : 3513 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1294

theorem threshold_m1295 : epeakE 3516 1295 < (1 + (8 / 3) * (2 / 3) ^ 1295) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3516) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3516) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3516 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1294) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1295) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1296) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1295) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1295 {s : ℕ} (hs : 3516 ≤ s) :
    epeakE s 1295 < (1 + (8 / 3) * (2 / 3) ^ 1295) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1295

theorem dc_neg_of_ge_m1295 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1295)) / 16 + G / (64 * 3 ^ 1295))
        + epeakE s 1295)
    (hs : 3516 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1295

end CollatzConjecture.EPeakDcThresholdsExt161
