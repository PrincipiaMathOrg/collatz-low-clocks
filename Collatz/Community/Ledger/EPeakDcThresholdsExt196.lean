import Collatz.Community.Ledger.EPeakDcThresholdsExt186

-- [lean-e] dc sign thresholds m=1568..1575 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt186; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt196

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1568 : epeakE 4255 1568 < (1 + (8 / 3) * (2 / 3) ^ 1568) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4255) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4255) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4255 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1567) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1568) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1569) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1568) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1568 {s : ℕ} (hs : 4255 ≤ s) :
    epeakE s 1568 < (1 + (8 / 3) * (2 / 3) ^ 1568) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1568

theorem dc_neg_of_ge_m1568 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1568)) / 16 + G / (64 * 3 ^ 1568))
        + epeakE s 1568)
    (hs : 4255 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1568


theorem threshold_m1569 : epeakE 4258 1569 < (1 + (8 / 3) * (2 / 3) ^ 1569) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4258) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4258) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4258 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1568) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1569) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1570) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1569) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1569 {s : ℕ} (hs : 4258 ≤ s) :
    epeakE s 1569 < (1 + (8 / 3) * (2 / 3) ^ 1569) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1569

theorem dc_neg_of_ge_m1569 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1569)) / 16 + G / (64 * 3 ^ 1569))
        + epeakE s 1569)
    (hs : 4258 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1569


theorem threshold_m1570 : epeakE 4261 1570 < (1 + (8 / 3) * (2 / 3) ^ 1570) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4261) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4261) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4261 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1569) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1570) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1571) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1570) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1570 {s : ℕ} (hs : 4261 ≤ s) :
    epeakE s 1570 < (1 + (8 / 3) * (2 / 3) ^ 1570) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1570

theorem dc_neg_of_ge_m1570 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1570)) / 16 + G / (64 * 3 ^ 1570))
        + epeakE s 1570)
    (hs : 4261 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1570


theorem threshold_m1571 : epeakE 4264 1571 < (1 + (8 / 3) * (2 / 3) ^ 1571) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4264) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4264) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4264 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1570) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1571) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1572) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1571) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1571 {s : ℕ} (hs : 4264 ≤ s) :
    epeakE s 1571 < (1 + (8 / 3) * (2 / 3) ^ 1571) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1571

theorem dc_neg_of_ge_m1571 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1571)) / 16 + G / (64 * 3 ^ 1571))
        + epeakE s 1571)
    (hs : 4264 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1571


theorem threshold_m1572 : epeakE 4266 1572 < (1 + (8 / 3) * (2 / 3) ^ 1572) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4266) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4266) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4266 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1571) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1572) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1573) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1572) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1572 {s : ℕ} (hs : 4266 ≤ s) :
    epeakE s 1572 < (1 + (8 / 3) * (2 / 3) ^ 1572) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1572

theorem dc_neg_of_ge_m1572 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1572)) / 16 + G / (64 * 3 ^ 1572))
        + epeakE s 1572)
    (hs : 4266 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1572


theorem threshold_m1573 : epeakE 4269 1573 < (1 + (8 / 3) * (2 / 3) ^ 1573) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4269) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4269) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4269 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1572) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1573) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1574) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1573) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1573 {s : ℕ} (hs : 4269 ≤ s) :
    epeakE s 1573 < (1 + (8 / 3) * (2 / 3) ^ 1573) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1573

theorem dc_neg_of_ge_m1573 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1573)) / 16 + G / (64 * 3 ^ 1573))
        + epeakE s 1573)
    (hs : 4269 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1573


theorem threshold_m1574 : epeakE 4272 1574 < (1 + (8 / 3) * (2 / 3) ^ 1574) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4272) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4272) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4272 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1573) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1574) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1575) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1574) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1574 {s : ℕ} (hs : 4272 ≤ s) :
    epeakE s 1574 < (1 + (8 / 3) * (2 / 3) ^ 1574) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1574

theorem dc_neg_of_ge_m1574 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1574)) / 16 + G / (64 * 3 ^ 1574))
        + epeakE s 1574)
    (hs : 4272 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1574


theorem threshold_m1575 : epeakE 4274 1575 < (1 + (8 / 3) * (2 / 3) ^ 1575) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4274) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4274) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4274 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1574) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1575) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1576) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1575) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1575 {s : ℕ} (hs : 4274 ≤ s) :
    epeakE s 1575 < (1 + (8 / 3) * (2 / 3) ^ 1575) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1575

theorem dc_neg_of_ge_m1575 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1575)) / 16 + G / (64 * 3 ^ 1575))
        + epeakE s 1575)
    (hs : 4274 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1575


end CollatzConjecture.EPeakDcThresholdsExt196
