import Collatz.Community.Ledger.EPeakDcThresholdsExt300

/- [lean-e] dc sign thresholds m=2560..2567 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt320

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2560 : epeakE 6943 2560 < (1 + (8 / 3) * (2 / 3) ^ 2560) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6943) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6943) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6943 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2559) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2560) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2561) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2560) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2560 {s : ℕ} (hs : 6943 ≤ s) :
    epeakE s 2560 < (1 + (8 / 3) * (2 / 3) ^ 2560) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2560

theorem dc_neg_of_ge_m2560 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2560)) / 16 + G / (64 * 3 ^ 2560))
        + epeakE s 2560)
    (hs : 6943 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2560

theorem threshold_m2561 : epeakE 6946 2561 < (1 + (8 / 3) * (2 / 3) ^ 2561) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6946) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6946) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6946 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2560) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2561) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2562) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2561) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2561 {s : ℕ} (hs : 6946 ≤ s) :
    epeakE s 2561 < (1 + (8 / 3) * (2 / 3) ^ 2561) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2561

theorem dc_neg_of_ge_m2561 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2561)) / 16 + G / (64 * 3 ^ 2561))
        + epeakE s 2561)
    (hs : 6946 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2561

theorem threshold_m2562 : epeakE 6949 2562 < (1 + (8 / 3) * (2 / 3) ^ 2562) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6949) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6949) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6949 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2561) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2562) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2563) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2562) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2562 {s : ℕ} (hs : 6949 ≤ s) :
    epeakE s 2562 < (1 + (8 / 3) * (2 / 3) ^ 2562) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2562

theorem dc_neg_of_ge_m2562 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2562)) / 16 + G / (64 * 3 ^ 2562))
        + epeakE s 2562)
    (hs : 6949 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2562

theorem threshold_m2563 : epeakE 6951 2563 < (1 + (8 / 3) * (2 / 3) ^ 2563) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6951) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6951) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6951 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2562) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2563) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2564) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2563) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2563 {s : ℕ} (hs : 6951 ≤ s) :
    epeakE s 2563 < (1 + (8 / 3) * (2 / 3) ^ 2563) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2563

theorem dc_neg_of_ge_m2563 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2563)) / 16 + G / (64 * 3 ^ 2563))
        + epeakE s 2563)
    (hs : 6951 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2563

theorem threshold_m2564 : epeakE 6954 2564 < (1 + (8 / 3) * (2 / 3) ^ 2564) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6954) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6954) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6954 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2563) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2564) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2565) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2564) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2564 {s : ℕ} (hs : 6954 ≤ s) :
    epeakE s 2564 < (1 + (8 / 3) * (2 / 3) ^ 2564) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2564

theorem dc_neg_of_ge_m2564 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2564)) / 16 + G / (64 * 3 ^ 2564))
        + epeakE s 2564)
    (hs : 6954 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2564

theorem threshold_m2565 : epeakE 6957 2565 < (1 + (8 / 3) * (2 / 3) ^ 2565) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6957) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6957) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6957 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2564) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2565) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2566) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2565) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2565 {s : ℕ} (hs : 6957 ≤ s) :
    epeakE s 2565 < (1 + (8 / 3) * (2 / 3) ^ 2565) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2565

theorem dc_neg_of_ge_m2565 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2565)) / 16 + G / (64 * 3 ^ 2565))
        + epeakE s 2565)
    (hs : 6957 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2565

theorem threshold_m2566 : epeakE 6959 2566 < (1 + (8 / 3) * (2 / 3) ^ 2566) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6959) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6959) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6959 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2565) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2566) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2567) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2566) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2566 {s : ℕ} (hs : 6959 ≤ s) :
    epeakE s 2566 < (1 + (8 / 3) * (2 / 3) ^ 2566) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2566

theorem dc_neg_of_ge_m2566 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2566)) / 16 + G / (64 * 3 ^ 2566))
        + epeakE s 2566)
    (hs : 6959 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2566

theorem threshold_m2567 : epeakE 6962 2567 < (1 + (8 / 3) * (2 / 3) ^ 2567) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6962) = ((108 / 125 : ℝ) ^ 128) ^ 54 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6962) = ((2 / 3 : ℝ) ^ 128) ^ 54 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6962 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2566) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2567) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2568) = ((3 : ℝ) ^ 128) ^ 20 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2567) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2567 {s : ℕ} (hs : 6962 ≤ s) :
    epeakE s 2567 < (1 + (8 / 3) * (2 / 3) ^ 2567) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2567

theorem dc_neg_of_ge_m2567 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2567)) / 16 + G / (64 * 3 ^ 2567))
        + epeakE s 2567)
    (hs : 6962 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2567

end CollatzConjecture.EPeakDcThresholdsExt320
