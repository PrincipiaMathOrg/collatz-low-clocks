import Collatz.Community.Ledger.EPeakDcThresholdsExt289

/- [lean-e] dc sign thresholds m=2360..2367 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt289; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt295

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2360 : epeakE 6401 2360 < (1 + (8 / 3) * (2 / 3) ^ 2360) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6401) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6401) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6401 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2359) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2360) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2361) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2360) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2360 {s : ℕ} (hs : 6401 ≤ s) :
    epeakE s 2360 < (1 + (8 / 3) * (2 / 3) ^ 2360) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2360

theorem dc_neg_of_ge_m2360 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2360)) / 16 + G / (64 * 3 ^ 2360))
        + epeakE s 2360)
    (hs : 6401 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2360

theorem threshold_m2361 : epeakE 6404 2361 < (1 + (8 / 3) * (2 / 3) ^ 2361) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6404) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6404) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6404 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2360) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2361) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2362) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2361) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2361 {s : ℕ} (hs : 6404 ≤ s) :
    epeakE s 2361 < (1 + (8 / 3) * (2 / 3) ^ 2361) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2361

theorem dc_neg_of_ge_m2361 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2361)) / 16 + G / (64 * 3 ^ 2361))
        + epeakE s 2361)
    (hs : 6404 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2361

theorem threshold_m2362 : epeakE 6407 2362 < (1 + (8 / 3) * (2 / 3) ^ 2362) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6407) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6407) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6407 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2361) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2362) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2363) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2362) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2362 {s : ℕ} (hs : 6407 ≤ s) :
    epeakE s 2362 < (1 + (8 / 3) * (2 / 3) ^ 2362) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2362

theorem dc_neg_of_ge_m2362 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2362)) / 16 + G / (64 * 3 ^ 2362))
        + epeakE s 2362)
    (hs : 6407 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2362

theorem threshold_m2363 : epeakE 6409 2363 < (1 + (8 / 3) * (2 / 3) ^ 2363) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6409) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6409) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6409 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2362) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2363) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2364) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2363) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2363 {s : ℕ} (hs : 6409 ≤ s) :
    epeakE s 2363 < (1 + (8 / 3) * (2 / 3) ^ 2363) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2363

theorem dc_neg_of_ge_m2363 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2363)) / 16 + G / (64 * 3 ^ 2363))
        + epeakE s 2363)
    (hs : 6409 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2363

theorem threshold_m2364 : epeakE 6412 2364 < (1 + (8 / 3) * (2 / 3) ^ 2364) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6412) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6412) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6412 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2363) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2364) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2365) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2364) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2364 {s : ℕ} (hs : 6412 ≤ s) :
    epeakE s 2364 < (1 + (8 / 3) * (2 / 3) ^ 2364) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2364

theorem dc_neg_of_ge_m2364 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2364)) / 16 + G / (64 * 3 ^ 2364))
        + epeakE s 2364)
    (hs : 6412 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2364

theorem threshold_m2365 : epeakE 6415 2365 < (1 + (8 / 3) * (2 / 3) ^ 2365) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6415) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6415) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6415 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2364) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2365) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2366) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2365) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2365 {s : ℕ} (hs : 6415 ≤ s) :
    epeakE s 2365 < (1 + (8 / 3) * (2 / 3) ^ 2365) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2365

theorem dc_neg_of_ge_m2365 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2365)) / 16 + G / (64 * 3 ^ 2365))
        + epeakE s 2365)
    (hs : 6415 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2365

theorem threshold_m2366 : epeakE 6418 2366 < (1 + (8 / 3) * (2 / 3) ^ 2366) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6418) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6418) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6418 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2365) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2366) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2367) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2366) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2366 {s : ℕ} (hs : 6418 ≤ s) :
    epeakE s 2366 < (1 + (8 / 3) * (2 / 3) ^ 2366) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2366

theorem dc_neg_of_ge_m2366 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2366)) / 16 + G / (64 * 3 ^ 2366))
        + epeakE s 2366)
    (hs : 6418 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2366

theorem threshold_m2367 : epeakE 6420 2367 < (1 + (8 / 3) * (2 / 3) ^ 2367) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6420) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6420) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6420 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2366) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2367) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2368) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2367) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2367 {s : ℕ} (hs : 6420 ≤ s) :
    epeakE s 2367 < (1 + (8 / 3) * (2 / 3) ^ 2367) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2367

theorem dc_neg_of_ge_m2367 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2367)) / 16 + G / (64 * 3 ^ 2367))
        + epeakE s 2367)
    (hs : 6420 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2367

end CollatzConjecture.EPeakDcThresholdsExt295
