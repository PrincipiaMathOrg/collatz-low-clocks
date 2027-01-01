import Collatz.Community.Ledger.EPeakDcThresholdsExt65

/- [lean-e] dc sign thresholds m=528..535 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt66

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m528 : epeakE 1438 528 < (1 + (8 / 3) * (2 / 3) ^ 528) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1438) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1438) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 528) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 528) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1438 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (528 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (528 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m528 {s : ℕ} (hs : 1438 ≤ s) :
    epeakE s 528 < (1 + (8 / 3) * (2 / 3) ^ 528) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m528

theorem dc_neg_of_ge_m528 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 528)) / 16 + G / (64 * 3 ^ 528))
        + epeakE s 528)
    (hs : 1438 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m528

theorem threshold_m529 : epeakE 1440 529 < (1 + (8 / 3) * (2 / 3) ^ 529) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1440) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1440) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 529) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 529) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1440 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (529 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (529 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m529 {s : ℕ} (hs : 1440 ≤ s) :
    epeakE s 529 < (1 + (8 / 3) * (2 / 3) ^ 529) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m529

theorem dc_neg_of_ge_m529 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 529)) / 16 + G / (64 * 3 ^ 529))
        + epeakE s 529)
    (hs : 1440 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m529

theorem threshold_m530 : epeakE 1443 530 < (1 + (8 / 3) * (2 / 3) ^ 530) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1443) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1443) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 530) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 530) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1443 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (530 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (530 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m530 {s : ℕ} (hs : 1443 ≤ s) :
    epeakE s 530 < (1 + (8 / 3) * (2 / 3) ^ 530) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m530

theorem dc_neg_of_ge_m530 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 530)) / 16 + G / (64 * 3 ^ 530))
        + epeakE s 530)
    (hs : 1443 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m530

theorem threshold_m531 : epeakE 1446 531 < (1 + (8 / 3) * (2 / 3) ^ 531) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1446) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1446) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 531) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 531) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1446 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (531 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (531 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m531 {s : ℕ} (hs : 1446 ≤ s) :
    epeakE s 531 < (1 + (8 / 3) * (2 / 3) ^ 531) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m531

theorem dc_neg_of_ge_m531 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 531)) / 16 + G / (64 * 3 ^ 531))
        + epeakE s 531)
    (hs : 1446 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m531

theorem threshold_m532 : epeakE 1448 532 < (1 + (8 / 3) * (2 / 3) ^ 532) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1448) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1448) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 532) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 532) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1448 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (532 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (532 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m532 {s : ℕ} (hs : 1448 ≤ s) :
    epeakE s 532 < (1 + (8 / 3) * (2 / 3) ^ 532) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m532

theorem dc_neg_of_ge_m532 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 532)) / 16 + G / (64 * 3 ^ 532))
        + epeakE s 532)
    (hs : 1448 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m532

theorem threshold_m533 : epeakE 1451 533 < (1 + (8 / 3) * (2 / 3) ^ 533) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1451) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1451) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 533) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 533) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1451 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (533 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (533 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m533 {s : ℕ} (hs : 1451 ≤ s) :
    epeakE s 533 < (1 + (8 / 3) * (2 / 3) ^ 533) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m533

theorem dc_neg_of_ge_m533 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 533)) / 16 + G / (64 * 3 ^ 533))
        + epeakE s 533)
    (hs : 1451 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m533

theorem threshold_m534 : epeakE 1454 534 < (1 + (8 / 3) * (2 / 3) ^ 534) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1454) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1454) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 534) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 534) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1454 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (534 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (534 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m534 {s : ℕ} (hs : 1454 ≤ s) :
    epeakE s 534 < (1 + (8 / 3) * (2 / 3) ^ 534) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m534

theorem dc_neg_of_ge_m534 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 534)) / 16 + G / (64 * 3 ^ 534))
        + epeakE s 534)
    (hs : 1454 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m534

theorem threshold_m535 : epeakE 1456 535 < (1 + (8 / 3) * (2 / 3) ^ 535) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1456) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1456) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 535) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 535) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1456 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (535 - 1)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (535 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m535 {s : ℕ} (hs : 1456 ≤ s) :
    epeakE s 535 < (1 + (8 / 3) * (2 / 3) ^ 535) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m535

theorem dc_neg_of_ge_m535 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 535)) / 16 + G / (64 * 3 ^ 535))
        + epeakE s 535)
    (hs : 1456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m535

end CollatzConjecture.EPeakDcThresholdsExt66
