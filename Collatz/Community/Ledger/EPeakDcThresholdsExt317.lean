import Collatz.Community.Ledger.EPeakDcThresholdsExt308

/- [lean-e] dc sign thresholds m=2536..2543 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt317

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2536 : epeakE 6878 2536 < (1 + (8 / 3) * (2 / 3) ^ 2536) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6878) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6878) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6878 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2535) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2536) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2537) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2536) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2536 {s : ℕ} (hs : 6878 ≤ s) :
    epeakE s 2536 < (1 + (8 / 3) * (2 / 3) ^ 2536) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2536

theorem dc_neg_of_ge_m2536 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2536)) / 16 + G / (64 * 3 ^ 2536))
        + epeakE s 2536)
    (hs : 6878 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2536

theorem threshold_m2537 : epeakE 6881 2537 < (1 + (8 / 3) * (2 / 3) ^ 2537) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6881) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6881) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6881 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2536) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2537) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2538) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2537) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2537 {s : ℕ} (hs : 6881 ≤ s) :
    epeakE s 2537 < (1 + (8 / 3) * (2 / 3) ^ 2537) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2537

theorem dc_neg_of_ge_m2537 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2537)) / 16 + G / (64 * 3 ^ 2537))
        + epeakE s 2537)
    (hs : 6881 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2537

theorem threshold_m2538 : epeakE 6884 2538 < (1 + (8 / 3) * (2 / 3) ^ 2538) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6884) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6884) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6884 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2537) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2538) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2539) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2538) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2538 {s : ℕ} (hs : 6884 ≤ s) :
    epeakE s 2538 < (1 + (8 / 3) * (2 / 3) ^ 2538) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2538

theorem dc_neg_of_ge_m2538 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2538)) / 16 + G / (64 * 3 ^ 2538))
        + epeakE s 2538)
    (hs : 6884 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2538

theorem threshold_m2539 : epeakE 6886 2539 < (1 + (8 / 3) * (2 / 3) ^ 2539) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6886) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6886) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6886 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2538) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2539) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2540) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2539) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2539 {s : ℕ} (hs : 6886 ≤ s) :
    epeakE s 2539 < (1 + (8 / 3) * (2 / 3) ^ 2539) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2539

theorem dc_neg_of_ge_m2539 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2539)) / 16 + G / (64 * 3 ^ 2539))
        + epeakE s 2539)
    (hs : 6886 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2539

theorem threshold_m2540 : epeakE 6889 2540 < (1 + (8 / 3) * (2 / 3) ^ 2540) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6889) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6889) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6889 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2539) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2540) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2541) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2540) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2540 {s : ℕ} (hs : 6889 ≤ s) :
    epeakE s 2540 < (1 + (8 / 3) * (2 / 3) ^ 2540) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2540

theorem dc_neg_of_ge_m2540 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2540)) / 16 + G / (64 * 3 ^ 2540))
        + epeakE s 2540)
    (hs : 6889 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2540

theorem threshold_m2541 : epeakE 6892 2541 < (1 + (8 / 3) * (2 / 3) ^ 2541) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6892) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6892) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6892 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2540) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2541) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2542) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2541) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2541 {s : ℕ} (hs : 6892 ≤ s) :
    epeakE s 2541 < (1 + (8 / 3) * (2 / 3) ^ 2541) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2541

theorem dc_neg_of_ge_m2541 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2541)) / 16 + G / (64 * 3 ^ 2541))
        + epeakE s 2541)
    (hs : 6892 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2541

theorem threshold_m2542 : epeakE 6894 2542 < (1 + (8 / 3) * (2 / 3) ^ 2542) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6894) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6894) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6894 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2541) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2542) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2543) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2542) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2542 {s : ℕ} (hs : 6894 ≤ s) :
    epeakE s 2542 < (1 + (8 / 3) * (2 / 3) ^ 2542) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2542

theorem dc_neg_of_ge_m2542 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2542)) / 16 + G / (64 * 3 ^ 2542))
        + epeakE s 2542)
    (hs : 6894 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2542

theorem threshold_m2543 : epeakE 6897 2543 < (1 + (8 / 3) * (2 / 3) ^ 2543) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6897) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6897) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6897 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2542) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2543) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2544) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2543) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2543 {s : ℕ} (hs : 6897 ≤ s) :
    epeakE s 2543 < (1 + (8 / 3) * (2 / 3) ^ 2543) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2543

theorem dc_neg_of_ge_m2543 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2543)) / 16 + G / (64 * 3 ^ 2543))
        + epeakE s 2543)
    (hs : 6897 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2543

end CollatzConjecture.EPeakDcThresholdsExt317
