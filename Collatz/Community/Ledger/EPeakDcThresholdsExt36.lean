import Collatz.Community.Ledger.EPeakDcThresholdsExt35

/- [lean-e] dc sign thresholds m=288..295 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext35; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt36

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m288 : epeakE 787 288 < (1 + (8 / 3) * (2 / 3) ^ 288) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 787) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 787) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (787 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 287) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 288) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 289) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 288) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m288 {s : ℕ} (hs : 787 ≤ s) :
    epeakE s 288 < (1 + (8 / 3) * (2 / 3) ^ 288) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m288

theorem dc_neg_of_ge_m288 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 288)) / 16 + G / (64 * 3 ^ 288))
        + epeakE s 288)
    (hs : 787 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m288

theorem threshold_m289 : epeakE 790 289 < (1 + (8 / 3) * (2 / 3) ^ 289) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 790) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 790) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (790 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 288) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 289) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 290) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 289) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m289 {s : ℕ} (hs : 790 ≤ s) :
    epeakE s 289 < (1 + (8 / 3) * (2 / 3) ^ 289) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m289

theorem dc_neg_of_ge_m289 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 289)) / 16 + G / (64 * 3 ^ 289))
        + epeakE s 289)
    (hs : 790 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m289

theorem threshold_m290 : epeakE 793 290 < (1 + (8 / 3) * (2 / 3) ^ 290) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 793) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 793) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (793 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 289) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 290) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 291) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 290) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m290 {s : ℕ} (hs : 793 ≤ s) :
    epeakE s 290 < (1 + (8 / 3) * (2 / 3) ^ 290) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m290

theorem dc_neg_of_ge_m290 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 290)) / 16 + G / (64 * 3 ^ 290))
        + epeakE s 290)
    (hs : 793 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m290

theorem threshold_m291 : epeakE 795 291 < (1 + (8 / 3) * (2 / 3) ^ 291) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 795) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 795) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (795 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 290) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 291) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 292) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 291) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m291 {s : ℕ} (hs : 795 ≤ s) :
    epeakE s 291 < (1 + (8 / 3) * (2 / 3) ^ 291) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m291

theorem dc_neg_of_ge_m291 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 291)) / 16 + G / (64 * 3 ^ 291))
        + epeakE s 291)
    (hs : 795 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m291

theorem threshold_m292 : epeakE 798 292 < (1 + (8 / 3) * (2 / 3) ^ 292) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 798) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 798) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (798 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 291) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 292) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 293) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 292) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m292 {s : ℕ} (hs : 798 ≤ s) :
    epeakE s 292 < (1 + (8 / 3) * (2 / 3) ^ 292) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m292

theorem dc_neg_of_ge_m292 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 292)) / 16 + G / (64 * 3 ^ 292))
        + epeakE s 292)
    (hs : 798 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m292

theorem threshold_m293 : epeakE 801 293 < (1 + (8 / 3) * (2 / 3) ^ 293) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 801) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 801) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (801 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 292) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 293) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 294) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 293) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m293 {s : ℕ} (hs : 801 ≤ s) :
    epeakE s 293 < (1 + (8 / 3) * (2 / 3) ^ 293) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m293

theorem dc_neg_of_ge_m293 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 293)) / 16 + G / (64 * 3 ^ 293))
        + epeakE s 293)
    (hs : 801 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m293

theorem threshold_m294 : epeakE 803 294 < (1 + (8 / 3) * (2 / 3) ^ 294) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 803) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 803) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (803 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 293) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 294) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 295) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 294) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m294 {s : ℕ} (hs : 803 ≤ s) :
    epeakE s 294 < (1 + (8 / 3) * (2 / 3) ^ 294) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m294

theorem dc_neg_of_ge_m294 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 294)) / 16 + G / (64 * 3 ^ 294))
        + epeakE s 294)
    (hs : 803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m294

theorem threshold_m295 : epeakE 806 295 < (1 + (8 / 3) * (2 / 3) ^ 295) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 806) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 806) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (806 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 294) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 295) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 296) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 295) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m295 {s : ℕ} (hs : 806 ≤ s) :
    epeakE s 295 < (1 + (8 / 3) * (2 / 3) ^ 295) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m295

theorem dc_neg_of_ge_m295 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 295)) / 16 + G / (64 * 3 ^ 295))
        + epeakE s 295)
    (hs : 806 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m295

end CollatzConjecture.EPeakDcThresholdsExt36
