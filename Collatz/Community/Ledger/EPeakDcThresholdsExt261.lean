import Collatz.Community.Ledger.EPeakDcThresholdsExt252

/- [lean-e] dc sign thresholds m=2088..2095 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt252; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt261

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2088 : epeakE 5664 2088 < (1 + (8 / 3) * (2 / 3) ^ 2088) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5664) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5664) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5664 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2087) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2088) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2089) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2088) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2088 {s : ℕ} (hs : 5664 ≤ s) :
    epeakE s 2088 < (1 + (8 / 3) * (2 / 3) ^ 2088) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2088

theorem dc_neg_of_ge_m2088 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2088)) / 16 + G / (64 * 3 ^ 2088))
        + epeakE s 2088)
    (hs : 5664 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2088

theorem threshold_m2089 : epeakE 5667 2089 < (1 + (8 / 3) * (2 / 3) ^ 2089) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5667) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5667) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5667 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2088) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2089) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2090) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2089) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2089 {s : ℕ} (hs : 5667 ≤ s) :
    epeakE s 2089 < (1 + (8 / 3) * (2 / 3) ^ 2089) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2089

theorem dc_neg_of_ge_m2089 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2089)) / 16 + G / (64 * 3 ^ 2089))
        + epeakE s 2089)
    (hs : 5667 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2089

theorem threshold_m2090 : epeakE 5670 2090 < (1 + (8 / 3) * (2 / 3) ^ 2090) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5670) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5670) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5670 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2089) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2090) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2091) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2090) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2090 {s : ℕ} (hs : 5670 ≤ s) :
    epeakE s 2090 < (1 + (8 / 3) * (2 / 3) ^ 2090) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2090

theorem dc_neg_of_ge_m2090 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2090)) / 16 + G / (64 * 3 ^ 2090))
        + epeakE s 2090)
    (hs : 5670 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2090

theorem threshold_m2091 : epeakE 5672 2091 < (1 + (8 / 3) * (2 / 3) ^ 2091) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5672) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5672) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5672 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2090) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2091) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2092) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2091) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2091 {s : ℕ} (hs : 5672 ≤ s) :
    epeakE s 2091 < (1 + (8 / 3) * (2 / 3) ^ 2091) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2091

theorem dc_neg_of_ge_m2091 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2091)) / 16 + G / (64 * 3 ^ 2091))
        + epeakE s 2091)
    (hs : 5672 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2091

theorem threshold_m2092 : epeakE 5675 2092 < (1 + (8 / 3) * (2 / 3) ^ 2092) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5675) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5675) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5675 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2091) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2092) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2093) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2092) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2092 {s : ℕ} (hs : 5675 ≤ s) :
    epeakE s 2092 < (1 + (8 / 3) * (2 / 3) ^ 2092) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2092

theorem dc_neg_of_ge_m2092 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2092)) / 16 + G / (64 * 3 ^ 2092))
        + epeakE s 2092)
    (hs : 5675 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2092

theorem threshold_m2093 : epeakE 5678 2093 < (1 + (8 / 3) * (2 / 3) ^ 2093) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5678) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5678) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5678 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2092) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2093) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2094) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2093) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2093 {s : ℕ} (hs : 5678 ≤ s) :
    epeakE s 2093 < (1 + (8 / 3) * (2 / 3) ^ 2093) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2093

theorem dc_neg_of_ge_m2093 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2093)) / 16 + G / (64 * 3 ^ 2093))
        + epeakE s 2093)
    (hs : 5678 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2093

theorem threshold_m2094 : epeakE 5681 2094 < (1 + (8 / 3) * (2 / 3) ^ 2094) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5681) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5681) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5681 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2093) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2094) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2095) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2094) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2094 {s : ℕ} (hs : 5681 ≤ s) :
    epeakE s 2094 < (1 + (8 / 3) * (2 / 3) ^ 2094) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2094

theorem dc_neg_of_ge_m2094 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2094)) / 16 + G / (64 * 3 ^ 2094))
        + epeakE s 2094)
    (hs : 5681 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2094

theorem threshold_m2095 : epeakE 5683 2095 < (1 + (8 / 3) * (2 / 3) ^ 2095) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5683) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5683) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5683 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2094) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2095) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2096) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2095) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2095 {s : ℕ} (hs : 5683 ≤ s) :
    epeakE s 2095 < (1 + (8 / 3) * (2 / 3) ^ 2095) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2095

theorem dc_neg_of_ge_m2095 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2095)) / 16 + G / (64 * 3 ^ 2095))
        + epeakE s 2095)
    (hs : 5683 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2095

end CollatzConjecture.EPeakDcThresholdsExt261
