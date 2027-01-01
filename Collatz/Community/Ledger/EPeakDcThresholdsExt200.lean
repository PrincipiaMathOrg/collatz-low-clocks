import Collatz.Community.Ledger.EPeakDcThresholdsExt192

/- [lean-e] dc sign thresholds m=1600..1607 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt192; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt200

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1600 : epeakE 4342 1600 < (1 + (8 / 3) * (2 / 3) ^ 1600) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4342) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4342) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4342 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1599) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1600) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1601) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1600) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1600 {s : ℕ} (hs : 4342 ≤ s) :
    epeakE s 1600 < (1 + (8 / 3) * (2 / 3) ^ 1600) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1600

theorem dc_neg_of_ge_m1600 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1600)) / 16 + G / (64 * 3 ^ 1600))
        + epeakE s 1600)
    (hs : 4342 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1600

theorem threshold_m1601 : epeakE 4345 1601 < (1 + (8 / 3) * (2 / 3) ^ 1601) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4345) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4345) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4345 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1600) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1601) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1602) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1601) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1601 {s : ℕ} (hs : 4345 ≤ s) :
    epeakE s 1601 < (1 + (8 / 3) * (2 / 3) ^ 1601) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1601

theorem dc_neg_of_ge_m1601 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1601)) / 16 + G / (64 * 3 ^ 1601))
        + epeakE s 1601)
    (hs : 4345 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1601

theorem threshold_m1602 : epeakE 4348 1602 < (1 + (8 / 3) * (2 / 3) ^ 1602) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4348) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4348) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4348 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1601) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1602) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1603) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1602) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1602 {s : ℕ} (hs : 4348 ≤ s) :
    epeakE s 1602 < (1 + (8 / 3) * (2 / 3) ^ 1602) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1602

theorem dc_neg_of_ge_m1602 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1602)) / 16 + G / (64 * 3 ^ 1602))
        + epeakE s 1602)
    (hs : 4348 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1602

theorem threshold_m1603 : epeakE 4350 1603 < (1 + (8 / 3) * (2 / 3) ^ 1603) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4350) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4350) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4350 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1602) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1603) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1604) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1603) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1603 {s : ℕ} (hs : 4350 ≤ s) :
    epeakE s 1603 < (1 + (8 / 3) * (2 / 3) ^ 1603) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1603

theorem dc_neg_of_ge_m1603 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1603)) / 16 + G / (64 * 3 ^ 1603))
        + epeakE s 1603)
    (hs : 4350 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1603

theorem threshold_m1604 : epeakE 4353 1604 < (1 + (8 / 3) * (2 / 3) ^ 1604) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4353) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4353) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4353 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1603) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1604) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1605) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1604) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1604 {s : ℕ} (hs : 4353 ≤ s) :
    epeakE s 1604 < (1 + (8 / 3) * (2 / 3) ^ 1604) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1604

theorem dc_neg_of_ge_m1604 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1604)) / 16 + G / (64 * 3 ^ 1604))
        + epeakE s 1604)
    (hs : 4353 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1604

theorem threshold_m1605 : epeakE 4356 1605 < (1 + (8 / 3) * (2 / 3) ^ 1605) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4356) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4356) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4356 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1604) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1605) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1606) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1605) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1605 {s : ℕ} (hs : 4356 ≤ s) :
    epeakE s 1605 < (1 + (8 / 3) * (2 / 3) ^ 1605) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1605

theorem dc_neg_of_ge_m1605 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1605)) / 16 + G / (64 * 3 ^ 1605))
        + epeakE s 1605)
    (hs : 4356 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1605

theorem threshold_m1606 : epeakE 4358 1606 < (1 + (8 / 3) * (2 / 3) ^ 1606) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4358) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4358) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4358 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1605) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1606) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1607) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1606) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1606 {s : ℕ} (hs : 4358 ≤ s) :
    epeakE s 1606 < (1 + (8 / 3) * (2 / 3) ^ 1606) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1606

theorem dc_neg_of_ge_m1606 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1606)) / 16 + G / (64 * 3 ^ 1606))
        + epeakE s 1606)
    (hs : 4358 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1606

theorem threshold_m1607 : epeakE 4361 1607 < (1 + (8 / 3) * (2 / 3) ^ 1607) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4361) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4361) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4361 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1606) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1607) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1608) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1607) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1607 {s : ℕ} (hs : 4361 ≤ s) :
    epeakE s 1607 < (1 + (8 / 3) * (2 / 3) ^ 1607) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1607

theorem dc_neg_of_ge_m1607 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1607)) / 16 + G / (64 * 3 ^ 1607))
        + epeakE s 1607)
    (hs : 4361 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1607

end CollatzConjecture.EPeakDcThresholdsExt200
