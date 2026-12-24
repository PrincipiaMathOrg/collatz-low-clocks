import Collatz.Community.Ledger.EPeakDcThresholdsExt175

/- [lean-e] dc sign thresholds m=1464..1471 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt175; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt183

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1464 : epeakE 3974 1464 < (1 + (8 / 3) * (2 / 3) ^ 1464) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3974) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3974) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3974 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1463) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1464) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1465) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1464) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1464 {s : ℕ} (hs : 3974 ≤ s) :
    epeakE s 1464 < (1 + (8 / 3) * (2 / 3) ^ 1464) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1464

theorem dc_neg_of_ge_m1464 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1464)) / 16 + G / (64 * 3 ^ 1464))
        + epeakE s 1464)
    (hs : 3974 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1464

theorem threshold_m1465 : epeakE 3976 1465 < (1 + (8 / 3) * (2 / 3) ^ 1465) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3976) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3976) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3976 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1464) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1465) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1466) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1465) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1465 {s : ℕ} (hs : 3976 ≤ s) :
    epeakE s 1465 < (1 + (8 / 3) * (2 / 3) ^ 1465) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1465

theorem dc_neg_of_ge_m1465 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1465)) / 16 + G / (64 * 3 ^ 1465))
        + epeakE s 1465)
    (hs : 3976 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1465

theorem threshold_m1466 : epeakE 3979 1466 < (1 + (8 / 3) * (2 / 3) ^ 1466) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3979) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3979) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3979 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1465) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1466) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1467) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1466) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1466 {s : ℕ} (hs : 3979 ≤ s) :
    epeakE s 1466 < (1 + (8 / 3) * (2 / 3) ^ 1466) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1466

theorem dc_neg_of_ge_m1466 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1466)) / 16 + G / (64 * 3 ^ 1466))
        + epeakE s 1466)
    (hs : 3979 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1466

theorem threshold_m1467 : epeakE 3982 1467 < (1 + (8 / 3) * (2 / 3) ^ 1467) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3982) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3982) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3982 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1466) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1467) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1468) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1467) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1467 {s : ℕ} (hs : 3982 ≤ s) :
    epeakE s 1467 < (1 + (8 / 3) * (2 / 3) ^ 1467) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1467

theorem dc_neg_of_ge_m1467 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1467)) / 16 + G / (64 * 3 ^ 1467))
        + epeakE s 1467)
    (hs : 3982 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1467

theorem threshold_m1468 : epeakE 3984 1468 < (1 + (8 / 3) * (2 / 3) ^ 1468) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3984) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3984) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3984 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1467) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1468) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1469) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1468) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1468 {s : ℕ} (hs : 3984 ≤ s) :
    epeakE s 1468 < (1 + (8 / 3) * (2 / 3) ^ 1468) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1468

theorem dc_neg_of_ge_m1468 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1468)) / 16 + G / (64 * 3 ^ 1468))
        + epeakE s 1468)
    (hs : 3984 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1468

theorem threshold_m1469 : epeakE 3987 1469 < (1 + (8 / 3) * (2 / 3) ^ 1469) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3987) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3987) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3987 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1468) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1469) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1470) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1469) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1469 {s : ℕ} (hs : 3987 ≤ s) :
    epeakE s 1469 < (1 + (8 / 3) * (2 / 3) ^ 1469) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1469

theorem dc_neg_of_ge_m1469 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1469)) / 16 + G / (64 * 3 ^ 1469))
        + epeakE s 1469)
    (hs : 3987 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1469

theorem threshold_m1470 : epeakE 3990 1470 < (1 + (8 / 3) * (2 / 3) ^ 1470) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3990) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3990) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3990 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1469) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1470) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1471) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1470) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1470 {s : ℕ} (hs : 3990 ≤ s) :
    epeakE s 1470 < (1 + (8 / 3) * (2 / 3) ^ 1470) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1470

theorem dc_neg_of_ge_m1470 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1470)) / 16 + G / (64 * 3 ^ 1470))
        + epeakE s 1470)
    (hs : 3990 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1470

theorem threshold_m1471 : epeakE 3993 1471 < (1 + (8 / 3) * (2 / 3) ^ 1471) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3993) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3993) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3993 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1470) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1471) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1472) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1471) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1471 {s : ℕ} (hs : 3993 ≤ s) :
    epeakE s 1471 < (1 + (8 / 3) * (2 / 3) ^ 1471) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1471

theorem dc_neg_of_ge_m1471 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1471)) / 16 + G / (64 * 3 ^ 1471))
        + epeakE s 1471)
    (hs : 3993 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1471

end CollatzConjecture.EPeakDcThresholdsExt183
