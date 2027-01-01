import Collatz.Community.Ledger.EPeakDcThresholdsExt312

-- [lean-e] dc sign thresholds m=2552..2559 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt312; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt319

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2552 : epeakE 6922 2552 < (1 + (8 / 3) * (2 / 3) ^ 2552) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6922) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6922) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6924) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2551) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2552) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2553) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2552) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2552 {s : ℕ} (hs : 6922 ≤ s) :
    epeakE s 2552 < (1 + (8 / 3) * (2 / 3) ^ 2552) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2552

theorem dc_neg_of_ge_m2552 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2552)) / 16 + G / (64 * 3 ^ 2552))
        + epeakE s 2552)
    (hs : 6922 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2552

theorem threshold_m2553 : epeakE 6924 2553 < (1 + (8 / 3) * (2 / 3) ^ 2553) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6924) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6924) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6926) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2552) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2553) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2554) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2553) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2553 {s : ℕ} (hs : 6924 ≤ s) :
    epeakE s 2553 < (1 + (8 / 3) * (2 / 3) ^ 2553) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2553

theorem dc_neg_of_ge_m2553 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2553)) / 16 + G / (64 * 3 ^ 2553))
        + epeakE s 2553)
    (hs : 6924 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2553

theorem threshold_m2554 : epeakE 6927 2554 < (1 + (8 / 3) * (2 / 3) ^ 2554) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6927) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6927) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6929) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2553) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2554) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2555) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2554) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2554 {s : ℕ} (hs : 6927 ≤ s) :
    epeakE s 2554 < (1 + (8 / 3) * (2 / 3) ^ 2554) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2554

theorem dc_neg_of_ge_m2554 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2554)) / 16 + G / (64 * 3 ^ 2554))
        + epeakE s 2554)
    (hs : 6927 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2554

theorem threshold_m2555 : epeakE 6930 2555 < (1 + (8 / 3) * (2 / 3) ^ 2555) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6930) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6930) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6932) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2554) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2555) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2556) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2555) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2555 {s : ℕ} (hs : 6930 ≤ s) :
    epeakE s 2555 < (1 + (8 / 3) * (2 / 3) ^ 2555) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2555

theorem dc_neg_of_ge_m2555 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2555)) / 16 + G / (64 * 3 ^ 2555))
        + epeakE s 2555)
    (hs : 6930 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2555

theorem threshold_m2556 : epeakE 6932 2556 < (1 + (8 / 3) * (2 / 3) ^ 2556) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6932) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6932) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6934) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2555) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2556) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2557) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2556) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2556 {s : ℕ} (hs : 6932 ≤ s) :
    epeakE s 2556 < (1 + (8 / 3) * (2 / 3) ^ 2556) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2556

theorem dc_neg_of_ge_m2556 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2556)) / 16 + G / (64 * 3 ^ 2556))
        + epeakE s 2556)
    (hs : 6932 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2556

theorem threshold_m2557 : epeakE 6935 2557 < (1 + (8 / 3) * (2 / 3) ^ 2557) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6935) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6935) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6937) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2556) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2557) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2558) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2557) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2557 {s : ℕ} (hs : 6935 ≤ s) :
    epeakE s 2557 < (1 + (8 / 3) * (2 / 3) ^ 2557) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2557

theorem dc_neg_of_ge_m2557 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2557)) / 16 + G / (64 * 3 ^ 2557))
        + epeakE s 2557)
    (hs : 6935 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2557

theorem threshold_m2558 : epeakE 6938 2558 < (1 + (8 / 3) * (2 / 3) ^ 2558) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6938) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6938) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6940) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2557) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2558) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2559) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2558) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2558 {s : ℕ} (hs : 6938 ≤ s) :
    epeakE s 2558 < (1 + (8 / 3) * (2 / 3) ^ 2558) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2558

theorem dc_neg_of_ge_m2558 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2558)) / 16 + G / (64 * 3 ^ 2558))
        + epeakE s 2558)
    (hs : 6938 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2558

theorem threshold_m2559 : epeakE 6941 2559 < (1 + (8 / 3) * (2 / 3) ^ 2559) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6941) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6941) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6943) = (((2 : ℝ)) ^ 128) ^ 54 * ((2 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2558) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2559) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2560) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2559) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2559 {s : ℕ} (hs : 6941 ≤ s) :
    epeakE s 2559 < (1 + (8 / 3) * (2 / 3) ^ 2559) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2559

theorem dc_neg_of_ge_m2559 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2559)) / 16 + G / (64 * 3 ^ 2559))
        + epeakE s 2559)
    (hs : 6941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2559

end CollatzConjecture.EPeakDcThresholdsExt319
