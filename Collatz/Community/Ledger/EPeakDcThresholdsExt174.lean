import Collatz.Community.Ledger.EPeakDcThresholdsExt164

/- [lean-e] dc sign thresholds m=1392..1399 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt174

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1392 : epeakE 3779 1392 < (1 + (8 / 3) * (2 / 3) ^ 1392) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3779) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3779) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3779 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1391) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1392) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1393) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1392) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1392 {s : ℕ} (hs : 3779 ≤ s) :
    epeakE s 1392 < (1 + (8 / 3) * (2 / 3) ^ 1392) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1392

theorem dc_neg_of_ge_m1392 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1392)) / 16 + G / (64 * 3 ^ 1392))
        + epeakE s 1392)
    (hs : 3779 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1392

theorem threshold_m1393 : epeakE 3781 1393 < (1 + (8 / 3) * (2 / 3) ^ 1393) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3781) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3781) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3781 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1392) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1393) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1394) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1393) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1393 {s : ℕ} (hs : 3781 ≤ s) :
    epeakE s 1393 < (1 + (8 / 3) * (2 / 3) ^ 1393) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1393

theorem dc_neg_of_ge_m1393 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1393)) / 16 + G / (64 * 3 ^ 1393))
        + epeakE s 1393)
    (hs : 3781 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1393

theorem threshold_m1394 : epeakE 3784 1394 < (1 + (8 / 3) * (2 / 3) ^ 1394) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3784) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3784) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3784 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1393) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1394) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1395) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1394) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1394 {s : ℕ} (hs : 3784 ≤ s) :
    epeakE s 1394 < (1 + (8 / 3) * (2 / 3) ^ 1394) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1394

theorem dc_neg_of_ge_m1394 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1394)) / 16 + G / (64 * 3 ^ 1394))
        + epeakE s 1394)
    (hs : 3784 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1394

theorem threshold_m1395 : epeakE 3787 1395 < (1 + (8 / 3) * (2 / 3) ^ 1395) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3787) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3787) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3787 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1394) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1395) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1396) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1395) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1395 {s : ℕ} (hs : 3787 ≤ s) :
    epeakE s 1395 < (1 + (8 / 3) * (2 / 3) ^ 1395) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1395

theorem dc_neg_of_ge_m1395 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1395)) / 16 + G / (64 * 3 ^ 1395))
        + epeakE s 1395)
    (hs : 3787 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1395

theorem threshold_m1396 : epeakE 3789 1396 < (1 + (8 / 3) * (2 / 3) ^ 1396) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3789) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3789) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3789 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1395) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1396) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1397) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1396) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1396 {s : ℕ} (hs : 3789 ≤ s) :
    epeakE s 1396 < (1 + (8 / 3) * (2 / 3) ^ 1396) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1396

theorem dc_neg_of_ge_m1396 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1396)) / 16 + G / (64 * 3 ^ 1396))
        + epeakE s 1396)
    (hs : 3789 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1396

theorem threshold_m1397 : epeakE 3792 1397 < (1 + (8 / 3) * (2 / 3) ^ 1397) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3792) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3792) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3792 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1396) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1397) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1398) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1397) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1397 {s : ℕ} (hs : 3792 ≤ s) :
    epeakE s 1397 < (1 + (8 / 3) * (2 / 3) ^ 1397) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1397

theorem dc_neg_of_ge_m1397 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1397)) / 16 + G / (64 * 3 ^ 1397))
        + epeakE s 1397)
    (hs : 3792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1397

theorem threshold_m1398 : epeakE 3795 1398 < (1 + (8 / 3) * (2 / 3) ^ 1398) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3795) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3795) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3795 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1397) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1398) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1399) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1398) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1398 {s : ℕ} (hs : 3795 ≤ s) :
    epeakE s 1398 < (1 + (8 / 3) * (2 / 3) ^ 1398) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1398

theorem dc_neg_of_ge_m1398 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1398)) / 16 + G / (64 * 3 ^ 1398))
        + epeakE s 1398)
    (hs : 3795 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1398

theorem threshold_m1399 : epeakE 3797 1399 < (1 + (8 / 3) * (2 / 3) ^ 1399) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3797) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3797) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3797 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1398) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1399) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1400) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1399) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1399 {s : ℕ} (hs : 3797 ≤ s) :
    epeakE s 1399 < (1 + (8 / 3) * (2 / 3) ^ 1399) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1399

theorem dc_neg_of_ge_m1399 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1399)) / 16 + G / (64 * 3 ^ 1399))
        + epeakE s 1399)
    (hs : 3797 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1399

end CollatzConjecture.EPeakDcThresholdsExt174
