import Collatz.Community.Ledger.EPeakDcThresholdsExt287

/- [lean-e] dc sign thresholds m=2376..2383 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt287; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt297

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2376 : epeakE 6445 2376 < (1 + (8 / 3) * (2 / 3) ^ 2376) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6445) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6445) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6445 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2375) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2376) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2377) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2376) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2376 {s : ℕ} (hs : 6445 ≤ s) :
    epeakE s 2376 < (1 + (8 / 3) * (2 / 3) ^ 2376) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2376

theorem dc_neg_of_ge_m2376 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2376)) / 16 + G / (64 * 3 ^ 2376))
        + epeakE s 2376)
    (hs : 6445 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2376

theorem threshold_m2377 : epeakE 6447 2377 < (1 + (8 / 3) * (2 / 3) ^ 2377) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6447) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6447) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6447 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2376) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2377) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2378) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2377) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2377 {s : ℕ} (hs : 6447 ≤ s) :
    epeakE s 2377 < (1 + (8 / 3) * (2 / 3) ^ 2377) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2377

theorem dc_neg_of_ge_m2377 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2377)) / 16 + G / (64 * 3 ^ 2377))
        + epeakE s 2377)
    (hs : 6447 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2377

theorem threshold_m2378 : epeakE 6450 2378 < (1 + (8 / 3) * (2 / 3) ^ 2378) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6450) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6450) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6450 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2377) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2378) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2379) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2378) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2378 {s : ℕ} (hs : 6450 ≤ s) :
    epeakE s 2378 < (1 + (8 / 3) * (2 / 3) ^ 2378) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2378

theorem dc_neg_of_ge_m2378 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2378)) / 16 + G / (64 * 3 ^ 2378))
        + epeakE s 2378)
    (hs : 6450 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2378

theorem threshold_m2379 : epeakE 6453 2379 < (1 + (8 / 3) * (2 / 3) ^ 2379) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6453) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6453) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6453 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2378) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2379) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2380) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2379) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2379 {s : ℕ} (hs : 6453 ≤ s) :
    epeakE s 2379 < (1 + (8 / 3) * (2 / 3) ^ 2379) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2379

theorem dc_neg_of_ge_m2379 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2379)) / 16 + G / (64 * 3 ^ 2379))
        + epeakE s 2379)
    (hs : 6453 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2379

theorem threshold_m2380 : epeakE 6456 2380 < (1 + (8 / 3) * (2 / 3) ^ 2380) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6456) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6456) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6456 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2379) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2380) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2381) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2380) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2380 {s : ℕ} (hs : 6456 ≤ s) :
    epeakE s 2380 < (1 + (8 / 3) * (2 / 3) ^ 2380) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2380

theorem dc_neg_of_ge_m2380 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2380)) / 16 + G / (64 * 3 ^ 2380))
        + epeakE s 2380)
    (hs : 6456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2380

theorem threshold_m2381 : epeakE 6458 2381 < (1 + (8 / 3) * (2 / 3) ^ 2381) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6458) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6458) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6458 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2380) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2381) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2382) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2381) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2381 {s : ℕ} (hs : 6458 ≤ s) :
    epeakE s 2381 < (1 + (8 / 3) * (2 / 3) ^ 2381) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2381

theorem dc_neg_of_ge_m2381 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2381)) / 16 + G / (64 * 3 ^ 2381))
        + epeakE s 2381)
    (hs : 6458 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2381

theorem threshold_m2382 : epeakE 6461 2382 < (1 + (8 / 3) * (2 / 3) ^ 2382) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6461) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6461) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6461 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2381) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2382) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2383) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2382) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2382 {s : ℕ} (hs : 6461 ≤ s) :
    epeakE s 2382 < (1 + (8 / 3) * (2 / 3) ^ 2382) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2382

theorem dc_neg_of_ge_m2382 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2382)) / 16 + G / (64 * 3 ^ 2382))
        + epeakE s 2382)
    (hs : 6461 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2382

theorem threshold_m2383 : epeakE 6464 2383 < (1 + (8 / 3) * (2 / 3) ^ 2383) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6464) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6464) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6464 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2382) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2383) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2384) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2383) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2383 {s : ℕ} (hs : 6464 ≤ s) :
    epeakE s 2383 < (1 + (8 / 3) * (2 / 3) ^ 2383) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2383

theorem dc_neg_of_ge_m2383 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2383)) / 16 + G / (64 * 3 ^ 2383))
        + epeakE s 2383)
    (hs : 6464 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2383

end CollatzConjecture.EPeakDcThresholdsExt297
