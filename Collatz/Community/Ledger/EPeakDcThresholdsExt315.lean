import Collatz.Community.Ledger.EPeakDcThresholdsExt309

/- [lean-e] dc sign thresholds m=2520..2527 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext310-314 held/unlanded at claim time, imports landed Ext309 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt315

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2520 : epeakE 6835 2520 < (1 + (8 / 3) * (2 / 3) ^ 2520) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6835) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6835) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6835 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2519) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2520) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2521) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2520) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2520 {s : ℕ} (hs : 6835 ≤ s) :
    epeakE s 2520 < (1 + (8 / 3) * (2 / 3) ^ 2520) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2520

theorem dc_neg_of_ge_m2520 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2520)) / 16 + G / (64 * 3 ^ 2520))
        + epeakE s 2520)
    (hs : 6835 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2520

theorem threshold_m2521 : epeakE 6838 2521 < (1 + (8 / 3) * (2 / 3) ^ 2521) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6838) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6838) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6838 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2520) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2521) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2522) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2521) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2521 {s : ℕ} (hs : 6838 ≤ s) :
    epeakE s 2521 < (1 + (8 / 3) * (2 / 3) ^ 2521) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2521

theorem dc_neg_of_ge_m2521 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2521)) / 16 + G / (64 * 3 ^ 2521))
        + epeakE s 2521)
    (hs : 6838 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2521

theorem threshold_m2522 : epeakE 6840 2522 < (1 + (8 / 3) * (2 / 3) ^ 2522) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6840) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6840) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6840 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2521) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2522) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2523) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2522) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2522 {s : ℕ} (hs : 6840 ≤ s) :
    epeakE s 2522 < (1 + (8 / 3) * (2 / 3) ^ 2522) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2522

theorem dc_neg_of_ge_m2522 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2522)) / 16 + G / (64 * 3 ^ 2522))
        + epeakE s 2522)
    (hs : 6840 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2522

theorem threshold_m2523 : epeakE 6843 2523 < (1 + (8 / 3) * (2 / 3) ^ 2523) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6843) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6843) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6843 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2522) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2523) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2524) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2523) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2523 {s : ℕ} (hs : 6843 ≤ s) :
    epeakE s 2523 < (1 + (8 / 3) * (2 / 3) ^ 2523) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2523

theorem dc_neg_of_ge_m2523 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2523)) / 16 + G / (64 * 3 ^ 2523))
        + epeakE s 2523)
    (hs : 6843 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2523

theorem threshold_m2524 : epeakE 6846 2524 < (1 + (8 / 3) * (2 / 3) ^ 2524) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6846) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6846) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6846 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2523) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2524) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2525) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2524) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2524 {s : ℕ} (hs : 6846 ≤ s) :
    epeakE s 2524 < (1 + (8 / 3) * (2 / 3) ^ 2524) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2524

theorem dc_neg_of_ge_m2524 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2524)) / 16 + G / (64 * 3 ^ 2524))
        + epeakE s 2524)
    (hs : 6846 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2524

theorem threshold_m2525 : epeakE 6848 2525 < (1 + (8 / 3) * (2 / 3) ^ 2525) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6848) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6848) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6848 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2524) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2525) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2526) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2525) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2525 {s : ℕ} (hs : 6848 ≤ s) :
    epeakE s 2525 < (1 + (8 / 3) * (2 / 3) ^ 2525) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2525

theorem dc_neg_of_ge_m2525 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2525)) / 16 + G / (64 * 3 ^ 2525))
        + epeakE s 2525)
    (hs : 6848 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2525

theorem threshold_m2526 : epeakE 6851 2526 < (1 + (8 / 3) * (2 / 3) ^ 2526) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6851) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6851) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6851 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2525) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2526) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2527) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2526) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2526 {s : ℕ} (hs : 6851 ≤ s) :
    epeakE s 2526 < (1 + (8 / 3) * (2 / 3) ^ 2526) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2526

theorem dc_neg_of_ge_m2526 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2526)) / 16 + G / (64 * 3 ^ 2526))
        + epeakE s 2526)
    (hs : 6851 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2526

theorem threshold_m2527 : epeakE 6854 2527 < (1 + (8 / 3) * (2 / 3) ^ 2527) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6854) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6854) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6854 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2526) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2527) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2528) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2527) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2527 {s : ℕ} (hs : 6854 ≤ s) :
    epeakE s 2527 < (1 + (8 / 3) * (2 / 3) ^ 2527) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2527

theorem dc_neg_of_ge_m2527 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2527)) / 16 + G / (64 * 3 ^ 2527))
        + epeakE s 2527)
    (hs : 6854 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2527

end CollatzConjecture.EPeakDcThresholdsExt315
