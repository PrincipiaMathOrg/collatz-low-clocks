import Collatz.Community.Ledger.EPeakDcThresholdsExt69

/- [lean-e] dc sign thresholds m=560..567 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt70

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m560 : epeakE 1524 560 < (1 + (8 / 3) * (2 / 3) ^ 560) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1524) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1524) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1524 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 559) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 560) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 561) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 560) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m560 {s : ℕ} (hs : 1524 ≤ s) :
    epeakE s 560 < (1 + (8 / 3) * (2 / 3) ^ 560) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m560

theorem dc_neg_of_ge_m560 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 560)) / 16 + G / (64 * 3 ^ 560))
        + epeakE s 560)
    (hs : 1524 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m560

theorem threshold_m561 : epeakE 1527 561 < (1 + (8 / 3) * (2 / 3) ^ 561) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1527) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1527) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1527 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 560) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 561) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 562) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 561) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m561 {s : ℕ} (hs : 1527 ≤ s) :
    epeakE s 561 < (1 + (8 / 3) * (2 / 3) ^ 561) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m561

theorem dc_neg_of_ge_m561 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 561)) / 16 + G / (64 * 3 ^ 561))
        + epeakE s 561)
    (hs : 1527 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m561

theorem threshold_m562 : epeakE 1530 562 < (1 + (8 / 3) * (2 / 3) ^ 562) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1530) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1530) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1530 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 561) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 562) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 563) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 562) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m562 {s : ℕ} (hs : 1530 ≤ s) :
    epeakE s 562 < (1 + (8 / 3) * (2 / 3) ^ 562) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m562

theorem dc_neg_of_ge_m562 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 562)) / 16 + G / (64 * 3 ^ 562))
        + epeakE s 562)
    (hs : 1530 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m562

theorem threshold_m563 : epeakE 1532 563 < (1 + (8 / 3) * (2 / 3) ^ 563) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1532) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1532) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1532 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 562) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 563) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 564) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 563) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m563 {s : ℕ} (hs : 1532 ≤ s) :
    epeakE s 563 < (1 + (8 / 3) * (2 / 3) ^ 563) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m563

theorem dc_neg_of_ge_m563 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 563)) / 16 + G / (64 * 3 ^ 563))
        + epeakE s 563)
    (hs : 1532 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m563

theorem threshold_m564 : epeakE 1535 564 < (1 + (8 / 3) * (2 / 3) ^ 564) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1535) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1535) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1535 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 129 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 563) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 564) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 565) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 564) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m564 {s : ℕ} (hs : 1535 ≤ s) :
    epeakE s 564 < (1 + (8 / 3) * (2 / 3) ^ 564) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m564

theorem dc_neg_of_ge_m564 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 564)) / 16 + G / (64 * 3 ^ 564))
        + epeakE s 564)
    (hs : 1535 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m564

theorem threshold_m565 : epeakE 1538 565 < (1 + (8 / 3) * (2 / 3) ^ 565) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1538) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1538) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1538 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 564) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 565) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 566) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 565) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m565 {s : ℕ} (hs : 1538 ≤ s) :
    epeakE s 565 < (1 + (8 / 3) * (2 / 3) ^ 565) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m565

theorem dc_neg_of_ge_m565 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 565)) / 16 + G / (64 * 3 ^ 565))
        + epeakE s 565)
    (hs : 1538 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m565

theorem threshold_m566 : epeakE 1540 566 < (1 + (8 / 3) * (2 / 3) ^ 566) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1540) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1540) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1540 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 565) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 566) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 567) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 566) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m566 {s : ℕ} (hs : 1540 ≤ s) :
    epeakE s 566 < (1 + (8 / 3) * (2 / 3) ^ 566) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m566

theorem dc_neg_of_ge_m566 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 566)) / 16 + G / (64 * 3 ^ 566))
        + epeakE s 566)
    (hs : 1540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m566

theorem threshold_m567 : epeakE 1543 567 < (1 + (8 / 3) * (2 / 3) ^ 567) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1543) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1543) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1543 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 566) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 567) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 568) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 567) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m567 {s : ℕ} (hs : 1543 ≤ s) :
    epeakE s 567 < (1 + (8 / 3) * (2 / 3) ^ 567) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m567

theorem dc_neg_of_ge_m567 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 567)) / 16 + G / (64 * 3 ^ 567))
        + epeakE s 567)
    (hs : 1543 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m567

end CollatzConjecture.EPeakDcThresholdsExt70
