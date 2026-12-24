import Collatz.Community.Ledger.EPeakDcThresholdsExt202

/- [lean-e] dc sign thresholds m=1672..1679 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt202; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt209

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1672 : epeakE 4537 1672 < (1 + (8 / 3) * (2 / 3) ^ 1672) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4537) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4537) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4537 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1671) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1672) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1673) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1672) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1672 {s : ℕ} (hs : 4537 ≤ s) :
    epeakE s 1672 < (1 + (8 / 3) * (2 / 3) ^ 1672) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1672

theorem dc_neg_of_ge_m1672 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1672)) / 16 + G / (64 * 3 ^ 1672))
        + epeakE s 1672)
    (hs : 4537 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1672

theorem threshold_m1673 : epeakE 4540 1673 < (1 + (8 / 3) * (2 / 3) ^ 1673) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4540) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4540) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4540 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1672) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1673) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1674) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1673) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1673 {s : ℕ} (hs : 4540 ≤ s) :
    epeakE s 1673 < (1 + (8 / 3) * (2 / 3) ^ 1673) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1673

theorem dc_neg_of_ge_m1673 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1673)) / 16 + G / (64 * 3 ^ 1673))
        + epeakE s 1673)
    (hs : 4540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1673

theorem threshold_m1674 : epeakE 4543 1674 < (1 + (8 / 3) * (2 / 3) ^ 1674) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4543) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4543) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4543 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1673) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1674) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1675) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1674) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1674 {s : ℕ} (hs : 4543 ≤ s) :
    epeakE s 1674 < (1 + (8 / 3) * (2 / 3) ^ 1674) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1674

theorem dc_neg_of_ge_m1674 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1674)) / 16 + G / (64 * 3 ^ 1674))
        + epeakE s 1674)
    (hs : 4543 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1674

theorem threshold_m1675 : epeakE 4545 1675 < (1 + (8 / 3) * (2 / 3) ^ 1675) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4545) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4545) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4545 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1674) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1675) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1676) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1675) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1675 {s : ℕ} (hs : 4545 ≤ s) :
    epeakE s 1675 < (1 + (8 / 3) * (2 / 3) ^ 1675) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1675

theorem dc_neg_of_ge_m1675 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1675)) / 16 + G / (64 * 3 ^ 1675))
        + epeakE s 1675)
    (hs : 4545 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1675

theorem threshold_m1676 : epeakE 4548 1676 < (1 + (8 / 3) * (2 / 3) ^ 1676) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4548) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4548) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4548 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1675) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1676) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1677) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1676) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1676 {s : ℕ} (hs : 4548 ≤ s) :
    epeakE s 1676 < (1 + (8 / 3) * (2 / 3) ^ 1676) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1676

theorem dc_neg_of_ge_m1676 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1676)) / 16 + G / (64 * 3 ^ 1676))
        + epeakE s 1676)
    (hs : 4548 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1676

theorem threshold_m1677 : epeakE 4551 1677 < (1 + (8 / 3) * (2 / 3) ^ 1677) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4551) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4551) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4551 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1676) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1677) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1678) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1677) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1677 {s : ℕ} (hs : 4551 ≤ s) :
    epeakE s 1677 < (1 + (8 / 3) * (2 / 3) ^ 1677) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1677

theorem dc_neg_of_ge_m1677 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1677)) / 16 + G / (64 * 3 ^ 1677))
        + epeakE s 1677)
    (hs : 4551 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1677

theorem threshold_m1678 : epeakE 4553 1678 < (1 + (8 / 3) * (2 / 3) ^ 1678) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4553) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4553) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4553 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1677) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1678) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1679) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1678) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1678 {s : ℕ} (hs : 4553 ≤ s) :
    epeakE s 1678 < (1 + (8 / 3) * (2 / 3) ^ 1678) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1678

theorem dc_neg_of_ge_m1678 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1678)) / 16 + G / (64 * 3 ^ 1678))
        + epeakE s 1678)
    (hs : 4553 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1678

theorem threshold_m1679 : epeakE 4556 1679 < (1 + (8 / 3) * (2 / 3) ^ 1679) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4556) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4556) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4556 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1678) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1679) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1680) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1679) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1679 {s : ℕ} (hs : 4556 ≤ s) :
    epeakE s 1679 < (1 + (8 / 3) * (2 / 3) ^ 1679) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1679

theorem dc_neg_of_ge_m1679 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1679)) / 16 + G / (64 * 3 ^ 1679))
        + epeakE s 1679)
    (hs : 4556 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1679

end CollatzConjecture.EPeakDcThresholdsExt209
