import Collatz.Community.Ledger.EPeakDcThresholdsExt46

/- [lean-e] dc sign thresholds m=376..383 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt47

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m376 : epeakE 1026 376 < (1 + (8 / 3) * (2 / 3) ^ 376) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1026) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1026) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 376) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 376) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1026 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (376 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (376 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m376 {s : ℕ} (hs : 1026 ≤ s) :
    epeakE s 376 < (1 + (8 / 3) * (2 / 3) ^ 376) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m376

theorem dc_neg_of_ge_m376 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 376)) / 16 + G / (64 * 3 ^ 376))
        + epeakE s 376)
    (hs : 1026 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m376

theorem threshold_m377 : epeakE 1028 377 < (1 + (8 / 3) * (2 / 3) ^ 377) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1028) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1028) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 377) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 377) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1028 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (377 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (377 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m377 {s : ℕ} (hs : 1028 ≤ s) :
    epeakE s 377 < (1 + (8 / 3) * (2 / 3) ^ 377) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m377

theorem dc_neg_of_ge_m377 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 377)) / 16 + G / (64 * 3 ^ 377))
        + epeakE s 377)
    (hs : 1028 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m377

theorem threshold_m378 : epeakE 1031 378 < (1 + (8 / 3) * (2 / 3) ^ 378) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1031) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1031) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 378) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 378) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1031 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (378 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (378 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m378 {s : ℕ} (hs : 1031 ≤ s) :
    epeakE s 378 < (1 + (8 / 3) * (2 / 3) ^ 378) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m378

theorem dc_neg_of_ge_m378 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 378)) / 16 + G / (64 * 3 ^ 378))
        + epeakE s 378)
    (hs : 1031 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m378

theorem threshold_m379 : epeakE 1034 379 < (1 + (8 / 3) * (2 / 3) ^ 379) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1034) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1034) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 379) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 379) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1034 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (379 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (379 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m379 {s : ℕ} (hs : 1034 ≤ s) :
    epeakE s 379 < (1 + (8 / 3) * (2 / 3) ^ 379) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m379

theorem dc_neg_of_ge_m379 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 379)) / 16 + G / (64 * 3 ^ 379))
        + epeakE s 379)
    (hs : 1034 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m379

theorem threshold_m380 : epeakE 1037 380 < (1 + (8 / 3) * (2 / 3) ^ 380) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1037) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1037) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 380) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 380) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1037 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (380 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (380 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m380 {s : ℕ} (hs : 1037 ≤ s) :
    epeakE s 380 < (1 + (8 / 3) * (2 / 3) ^ 380) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m380

theorem dc_neg_of_ge_m380 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 380)) / 16 + G / (64 * 3 ^ 380))
        + epeakE s 380)
    (hs : 1037 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m380

theorem threshold_m381 : epeakE 1039 381 < (1 + (8 / 3) * (2 / 3) ^ 381) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1039) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1039) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 381) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 381) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1039 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (381 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (381 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m381 {s : ℕ} (hs : 1039 ≤ s) :
    epeakE s 381 < (1 + (8 / 3) * (2 / 3) ^ 381) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m381

theorem dc_neg_of_ge_m381 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 381)) / 16 + G / (64 * 3 ^ 381))
        + epeakE s 381)
    (hs : 1039 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m381

theorem threshold_m382 : epeakE 1042 382 < (1 + (8 / 3) * (2 / 3) ^ 382) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1042) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1042) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 382) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 382) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1042 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (382 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (382 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m382 {s : ℕ} (hs : 1042 ≤ s) :
    epeakE s 382 < (1 + (8 / 3) * (2 / 3) ^ 382) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m382

theorem dc_neg_of_ge_m382 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 382)) / 16 + G / (64 * 3 ^ 382))
        + epeakE s 382)
    (hs : 1042 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m382

theorem threshold_m383 : epeakE 1045 383 < (1 + (8 / 3) * (2 / 3) ^ 383) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1045) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1045) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 383) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 383) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1045 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (383 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (383 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m383 {s : ℕ} (hs : 1045 ≤ s) :
    epeakE s 383 < (1 + (8 / 3) * (2 / 3) ^ 383) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m383

theorem dc_neg_of_ge_m383 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 383)) / 16 + G / (64 * 3 ^ 383))
        + epeakE s 383)
    (hs : 1045 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m383

end CollatzConjecture.EPeakDcThresholdsExt47
