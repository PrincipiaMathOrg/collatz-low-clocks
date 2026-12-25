import Collatz.Community.Ledger.EPeakDcThresholdsExt306

/- [lean-e] dc sign thresholds m=2504..2511 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt306; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt313

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2504 : epeakE 6792 2504 < (1 + (8 / 3) * (2 / 3) ^ 2504) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6792) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6792) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6792 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2503) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2504) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2505) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2504) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2504 {s : ℕ} (hs : 6792 ≤ s) :
    epeakE s 2504 < (1 + (8 / 3) * (2 / 3) ^ 2504) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2504

theorem dc_neg_of_ge_m2504 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2504)) / 16 + G / (64 * 3 ^ 2504))
        + epeakE s 2504)
    (hs : 6792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2504

theorem threshold_m2505 : epeakE 6794 2505 < (1 + (8 / 3) * (2 / 3) ^ 2505) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6794) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6794) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6794 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2504) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2505) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2506) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2505) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2505 {s : ℕ} (hs : 6794 ≤ s) :
    epeakE s 2505 < (1 + (8 / 3) * (2 / 3) ^ 2505) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2505

theorem dc_neg_of_ge_m2505 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2505)) / 16 + G / (64 * 3 ^ 2505))
        + epeakE s 2505)
    (hs : 6794 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2505

theorem threshold_m2506 : epeakE 6797 2506 < (1 + (8 / 3) * (2 / 3) ^ 2506) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6797) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6797) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6797 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2505) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2506) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2507) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2506) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2506 {s : ℕ} (hs : 6797 ≤ s) :
    epeakE s 2506 < (1 + (8 / 3) * (2 / 3) ^ 2506) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2506

theorem dc_neg_of_ge_m2506 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2506)) / 16 + G / (64 * 3 ^ 2506))
        + epeakE s 2506)
    (hs : 6797 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2506

theorem threshold_m2507 : epeakE 6800 2507 < (1 + (8 / 3) * (2 / 3) ^ 2507) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6800) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6800) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6800 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2506) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2507) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2508) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2507) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2507 {s : ℕ} (hs : 6800 ≤ s) :
    epeakE s 2507 < (1 + (8 / 3) * (2 / 3) ^ 2507) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2507

theorem dc_neg_of_ge_m2507 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2507)) / 16 + G / (64 * 3 ^ 2507))
        + epeakE s 2507)
    (hs : 6800 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2507

theorem threshold_m2508 : epeakE 6802 2508 < (1 + (8 / 3) * (2 / 3) ^ 2508) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6802) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6802) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6802 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2507) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2508) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2509) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2508) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2508 {s : ℕ} (hs : 6802 ≤ s) :
    epeakE s 2508 < (1 + (8 / 3) * (2 / 3) ^ 2508) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2508

theorem dc_neg_of_ge_m2508 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2508)) / 16 + G / (64 * 3 ^ 2508))
        + epeakE s 2508)
    (hs : 6802 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2508

theorem threshold_m2509 : epeakE 6805 2509 < (1 + (8 / 3) * (2 / 3) ^ 2509) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6805) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6805) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6805 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2508) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2509) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2510) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2509) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2509 {s : ℕ} (hs : 6805 ≤ s) :
    epeakE s 2509 < (1 + (8 / 3) * (2 / 3) ^ 2509) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2509

theorem dc_neg_of_ge_m2509 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2509)) / 16 + G / (64 * 3 ^ 2509))
        + epeakE s 2509)
    (hs : 6805 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2509

theorem threshold_m2510 : epeakE 6808 2510 < (1 + (8 / 3) * (2 / 3) ^ 2510) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6808) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6808) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6808 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2509) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2510) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2511) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2510) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2510 {s : ℕ} (hs : 6808 ≤ s) :
    epeakE s 2510 < (1 + (8 / 3) * (2 / 3) ^ 2510) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2510

theorem dc_neg_of_ge_m2510 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2510)) / 16 + G / (64 * 3 ^ 2510))
        + epeakE s 2510)
    (hs : 6808 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2510

theorem threshold_m2511 : epeakE 6810 2511 < (1 + (8 / 3) * (2 / 3) ^ 2511) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6810) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6810) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6810 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2510) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2511) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2512) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2511) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2511 {s : ℕ} (hs : 6810 ≤ s) :
    epeakE s 2511 < (1 + (8 / 3) * (2 / 3) ^ 2511) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2511

theorem dc_neg_of_ge_m2511 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2511)) / 16 + G / (64 * 3 ^ 2511))
        + epeakE s 2511)
    (hs : 6810 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2511

end CollatzConjecture.EPeakDcThresholdsExt313
