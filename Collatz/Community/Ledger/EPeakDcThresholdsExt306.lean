import Collatz.Community.Ledger.EPeakDcThresholdsExt295

/- [lean-e] dc sign thresholds m=2448..2455 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt295; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt306

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2448 : epeakE 6640 2448 < (1 + (8 / 3) * (2 / 3) ^ 2448) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6640) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6640) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6640 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2447) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2448) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2449) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2448) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2448 {s : ℕ} (hs : 6640 ≤ s) :
    epeakE s 2448 < (1 + (8 / 3) * (2 / 3) ^ 2448) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2448

theorem dc_neg_of_ge_m2448 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2448)) / 16 + G / (64 * 3 ^ 2448))
        + epeakE s 2448)
    (hs : 6640 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2448

theorem threshold_m2449 : epeakE 6642 2449 < (1 + (8 / 3) * (2 / 3) ^ 2449) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6642) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6642) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6642 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2448) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2449) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2450) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2449) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2449 {s : ℕ} (hs : 6642 ≤ s) :
    epeakE s 2449 < (1 + (8 / 3) * (2 / 3) ^ 2449) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2449

theorem dc_neg_of_ge_m2449 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2449)) / 16 + G / (64 * 3 ^ 2449))
        + epeakE s 2449)
    (hs : 6642 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2449

theorem threshold_m2450 : epeakE 6645 2450 < (1 + (8 / 3) * (2 / 3) ^ 2450) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6645) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6645) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6645 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2449) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2450) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2451) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2450) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2450 {s : ℕ} (hs : 6645 ≤ s) :
    epeakE s 2450 < (1 + (8 / 3) * (2 / 3) ^ 2450) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2450

theorem dc_neg_of_ge_m2450 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2450)) / 16 + G / (64 * 3 ^ 2450))
        + epeakE s 2450)
    (hs : 6645 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2450

theorem threshold_m2451 : epeakE 6648 2451 < (1 + (8 / 3) * (2 / 3) ^ 2451) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6648) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6648) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6648 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2450) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2451) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2452) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2451) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2451 {s : ℕ} (hs : 6648 ≤ s) :
    epeakE s 2451 < (1 + (8 / 3) * (2 / 3) ^ 2451) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2451

theorem dc_neg_of_ge_m2451 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2451)) / 16 + G / (64 * 3 ^ 2451))
        + epeakE s 2451)
    (hs : 6648 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2451

theorem threshold_m2452 : epeakE 6651 2452 < (1 + (8 / 3) * (2 / 3) ^ 2452) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6651) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6651) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6651 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2451) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2452) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2453) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2452) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2452 {s : ℕ} (hs : 6651 ≤ s) :
    epeakE s 2452 < (1 + (8 / 3) * (2 / 3) ^ 2452) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2452

theorem dc_neg_of_ge_m2452 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2452)) / 16 + G / (64 * 3 ^ 2452))
        + epeakE s 2452)
    (hs : 6651 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2452

theorem threshold_m2453 : epeakE 6653 2453 < (1 + (8 / 3) * (2 / 3) ^ 2453) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6653) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6653) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6653 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2452) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2453) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2454) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2453) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2453 {s : ℕ} (hs : 6653 ≤ s) :
    epeakE s 2453 < (1 + (8 / 3) * (2 / 3) ^ 2453) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2453

theorem dc_neg_of_ge_m2453 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2453)) / 16 + G / (64 * 3 ^ 2453))
        + epeakE s 2453)
    (hs : 6653 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2453

theorem threshold_m2454 : epeakE 6656 2454 < (1 + (8 / 3) * (2 / 3) ^ 2454) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6656) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6656) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6656 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2453) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2454) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2455) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2454) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2454 {s : ℕ} (hs : 6656 ≤ s) :
    epeakE s 2454 < (1 + (8 / 3) * (2 / 3) ^ 2454) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2454

theorem dc_neg_of_ge_m2454 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2454)) / 16 + G / (64 * 3 ^ 2454))
        + epeakE s 2454)
    (hs : 6656 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2454

theorem threshold_m2455 : epeakE 6659 2455 < (1 + (8 / 3) * (2 / 3) ^ 2455) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6659) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6659) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6659 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2454) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2455) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2456) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2455) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2455 {s : ℕ} (hs : 6659 ≤ s) :
    epeakE s 2455 < (1 + (8 / 3) * (2 / 3) ^ 2455) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2455

theorem dc_neg_of_ge_m2455 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2455)) / 16 + G / (64 * 3 ^ 2455))
        + epeakE s 2455)
    (hs : 6659 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2455

end CollatzConjecture.EPeakDcThresholdsExt306
