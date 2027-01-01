import Collatz.Community.Ledger.EPeakDcThresholdsExt183

/- [lean-e] dc sign thresholds m=1544..1551 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt183; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt193

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1544 : epeakE 4190 1544 < (1 + (8 / 3) * (2 / 3) ^ 1544) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4190) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4190) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4190 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1543) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1544) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1545) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1544) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1544 {s : ℕ} (hs : 4190 ≤ s) :
    epeakE s 1544 < (1 + (8 / 3) * (2 / 3) ^ 1544) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1544

theorem dc_neg_of_ge_m1544 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1544)) / 16 + G / (64 * 3 ^ 1544))
        + epeakE s 1544)
    (hs : 4190 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1544

theorem threshold_m1545 : epeakE 4193 1545 < (1 + (8 / 3) * (2 / 3) ^ 1545) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4193) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4193) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4193 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1544) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1545) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1546) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1545) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1545 {s : ℕ} (hs : 4193 ≤ s) :
    epeakE s 1545 < (1 + (8 / 3) * (2 / 3) ^ 1545) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1545

theorem dc_neg_of_ge_m1545 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1545)) / 16 + G / (64 * 3 ^ 1545))
        + epeakE s 1545)
    (hs : 4193 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1545

theorem threshold_m1546 : epeakE 4196 1546 < (1 + (8 / 3) * (2 / 3) ^ 1546) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4196) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4196) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4196 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1545) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1546) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1547) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1546) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1546 {s : ℕ} (hs : 4196 ≤ s) :
    epeakE s 1546 < (1 + (8 / 3) * (2 / 3) ^ 1546) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1546

theorem dc_neg_of_ge_m1546 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1546)) / 16 + G / (64 * 3 ^ 1546))
        + epeakE s 1546)
    (hs : 4196 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1546

theorem threshold_m1547 : epeakE 4199 1547 < (1 + (8 / 3) * (2 / 3) ^ 1547) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4199) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4199) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4199 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1546) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1547) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1548) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1547) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1547 {s : ℕ} (hs : 4199 ≤ s) :
    epeakE s 1547 < (1 + (8 / 3) * (2 / 3) ^ 1547) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1547

theorem dc_neg_of_ge_m1547 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1547)) / 16 + G / (64 * 3 ^ 1547))
        + epeakE s 1547)
    (hs : 4199 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1547

theorem threshold_m1548 : epeakE 4201 1548 < (1 + (8 / 3) * (2 / 3) ^ 1548) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4201) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4201) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4201 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1547) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1548) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1549) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1548) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1548 {s : ℕ} (hs : 4201 ≤ s) :
    epeakE s 1548 < (1 + (8 / 3) * (2 / 3) ^ 1548) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1548

theorem dc_neg_of_ge_m1548 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1548)) / 16 + G / (64 * 3 ^ 1548))
        + epeakE s 1548)
    (hs : 4201 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1548

theorem threshold_m1549 : epeakE 4204 1549 < (1 + (8 / 3) * (2 / 3) ^ 1549) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4204) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4204) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4204 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1548) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1549) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1550) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1549) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1549 {s : ℕ} (hs : 4204 ≤ s) :
    epeakE s 1549 < (1 + (8 / 3) * (2 / 3) ^ 1549) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1549

theorem dc_neg_of_ge_m1549 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1549)) / 16 + G / (64 * 3 ^ 1549))
        + epeakE s 1549)
    (hs : 4204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1549

theorem threshold_m1550 : epeakE 4207 1550 < (1 + (8 / 3) * (2 / 3) ^ 1550) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4207) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4207) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4207 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1549) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1550) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1551) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1550) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1550 {s : ℕ} (hs : 4207 ≤ s) :
    epeakE s 1550 < (1 + (8 / 3) * (2 / 3) ^ 1550) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1550

theorem dc_neg_of_ge_m1550 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1550)) / 16 + G / (64 * 3 ^ 1550))
        + epeakE s 1550)
    (hs : 4207 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1550

theorem threshold_m1551 : epeakE 4209 1551 < (1 + (8 / 3) * (2 / 3) ^ 1551) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4209) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4209) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4209 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1550) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1551) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1552) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1551) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1551 {s : ℕ} (hs : 4209 ≤ s) :
    epeakE s 1551 < (1 + (8 / 3) * (2 / 3) ^ 1551) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1551

theorem dc_neg_of_ge_m1551 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1551)) / 16 + G / (64 * 3 ^ 1551))
        + epeakE s 1551)
    (hs : 4209 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1551

end CollatzConjecture.EPeakDcThresholdsExt193
