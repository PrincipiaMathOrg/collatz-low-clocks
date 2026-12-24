import Collatz.Community.Ledger.EPeakDcThresholdsExt307

/- [lean-e] dc sign thresholds m=2568..2575 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt307; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt321

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2568 : epeakE 6965 2568 < (1 + (8 / 3) * (2 / 3) ^ 2568) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6965) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6965) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6965 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2567) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2568) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2569) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2568) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2568 {s : ℕ} (hs : 6965 ≤ s) :
    epeakE s 2568 < (1 + (8 / 3) * (2 / 3) ^ 2568) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2568

theorem dc_neg_of_ge_m2568 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2568)) / 16 + G / (64 * 3 ^ 2568))
        + epeakE s 2568)
    (hs : 6965 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2568

theorem threshold_m2569 : epeakE 6968 2569 < (1 + (8 / 3) * (2 / 3) ^ 2569) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6968) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6968) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6968 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2568) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2569) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2570) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2569) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2569 {s : ℕ} (hs : 6968 ≤ s) :
    epeakE s 2569 < (1 + (8 / 3) * (2 / 3) ^ 2569) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2569

theorem dc_neg_of_ge_m2569 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2569)) / 16 + G / (64 * 3 ^ 2569))
        + epeakE s 2569)
    (hs : 6968 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2569

theorem threshold_m2570 : epeakE 6970 2570 < (1 + (8 / 3) * (2 / 3) ^ 2570) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6970) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6970) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6970 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2569) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2570) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2571) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2570) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2570 {s : ℕ} (hs : 6970 ≤ s) :
    epeakE s 2570 < (1 + (8 / 3) * (2 / 3) ^ 2570) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2570

theorem dc_neg_of_ge_m2570 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2570)) / 16 + G / (64 * 3 ^ 2570))
        + epeakE s 2570)
    (hs : 6970 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2570

theorem threshold_m2571 : epeakE 6973 2571 < (1 + (8 / 3) * (2 / 3) ^ 2571) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6973) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6973) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6973 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2570) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2571) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2572) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2571) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2571 {s : ℕ} (hs : 6973 ≤ s) :
    epeakE s 2571 < (1 + (8 / 3) * (2 / 3) ^ 2571) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2571

theorem dc_neg_of_ge_m2571 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2571)) / 16 + G / (64 * 3 ^ 2571))
        + epeakE s 2571)
    (hs : 6973 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2571

theorem threshold_m2572 : epeakE 6976 2572 < (1 + (8 / 3) * (2 / 3) ^ 2572) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6976) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6976) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6976 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2571) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2572) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2573) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2572) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2572 {s : ℕ} (hs : 6976 ≤ s) :
    epeakE s 2572 < (1 + (8 / 3) * (2 / 3) ^ 2572) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2572

theorem dc_neg_of_ge_m2572 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2572)) / 16 + G / (64 * 3 ^ 2572))
        + epeakE s 2572)
    (hs : 6976 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2572

theorem threshold_m2573 : epeakE 6978 2573 < (1 + (8 / 3) * (2 / 3) ^ 2573) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6978) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6978) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6978 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2572) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2573) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2574) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2573) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2573 {s : ℕ} (hs : 6978 ≤ s) :
    epeakE s 2573 < (1 + (8 / 3) * (2 / 3) ^ 2573) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2573

theorem dc_neg_of_ge_m2573 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2573)) / 16 + G / (64 * 3 ^ 2573))
        + epeakE s 2573)
    (hs : 6978 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2573

theorem threshold_m2574 : epeakE 6981 2574 < (1 + (8 / 3) * (2 / 3) ^ 2574) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6981) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6981) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6981 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2573) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2574) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2575) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2574) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2574 {s : ℕ} (hs : 6981 ≤ s) :
    epeakE s 2574 < (1 + (8 / 3) * (2 / 3) ^ 2574) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2574

theorem dc_neg_of_ge_m2574 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2574)) / 16 + G / (64 * 3 ^ 2574))
        + epeakE s 2574)
    (hs : 6981 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2574

theorem threshold_m2575 : epeakE 6984 2575 < (1 + (8 / 3) * (2 / 3) ^ 2575) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6984) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6984) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6984 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2574) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2575) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2576) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2575) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2575 {s : ℕ} (hs : 6984 ≤ s) :
    epeakE s 2575 < (1 + (8 / 3) * (2 / 3) ^ 2575) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2575

theorem dc_neg_of_ge_m2575 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2575)) / 16 + G / (64 * 3 ^ 2575))
        + epeakE s 2575)
    (hs : 6984 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2575

end CollatzConjecture.EPeakDcThresholdsExt321
