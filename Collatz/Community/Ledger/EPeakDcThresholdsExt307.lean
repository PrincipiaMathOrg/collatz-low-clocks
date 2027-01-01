import Collatz.Community.Ledger.EPeakDcThresholdsExt297

/- [lean-e] dc sign thresholds m=2456..2463 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt297; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt307

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2456 : epeakE 6661 2456 < (1 + (8 / 3) * (2 / 3) ^ 2456) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6661) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6661) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6661 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2455) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2456) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2457) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2456) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2456 {s : ℕ} (hs : 6661 ≤ s) :
    epeakE s 2456 < (1 + (8 / 3) * (2 / 3) ^ 2456) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2456

theorem dc_neg_of_ge_m2456 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2456)) / 16 + G / (64 * 3 ^ 2456))
        + epeakE s 2456)
    (hs : 6661 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2456

theorem threshold_m2457 : epeakE 6664 2457 < (1 + (8 / 3) * (2 / 3) ^ 2457) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6664) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6664) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6664 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2456) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2457) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2458) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2457) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2457 {s : ℕ} (hs : 6664 ≤ s) :
    epeakE s 2457 < (1 + (8 / 3) * (2 / 3) ^ 2457) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2457

theorem dc_neg_of_ge_m2457 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2457)) / 16 + G / (64 * 3 ^ 2457))
        + epeakE s 2457)
    (hs : 6664 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2457

theorem threshold_m2458 : epeakE 6667 2458 < (1 + (8 / 3) * (2 / 3) ^ 2458) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6667) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6667) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6667 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2457) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2458) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2459) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2458) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2458 {s : ℕ} (hs : 6667 ≤ s) :
    epeakE s 2458 < (1 + (8 / 3) * (2 / 3) ^ 2458) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2458

theorem dc_neg_of_ge_m2458 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2458)) / 16 + G / (64 * 3 ^ 2458))
        + epeakE s 2458)
    (hs : 6667 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2458

theorem threshold_m2459 : epeakE 6670 2459 < (1 + (8 / 3) * (2 / 3) ^ 2459) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6670) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6670) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6670 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2458) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2459) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2460) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2459) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2459 {s : ℕ} (hs : 6670 ≤ s) :
    epeakE s 2459 < (1 + (8 / 3) * (2 / 3) ^ 2459) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2459

theorem dc_neg_of_ge_m2459 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2459)) / 16 + G / (64 * 3 ^ 2459))
        + epeakE s 2459)
    (hs : 6670 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2459

theorem threshold_m2460 : epeakE 6672 2460 < (1 + (8 / 3) * (2 / 3) ^ 2460) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6672) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6672) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6672 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2459) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2460) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2461) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2460) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2460 {s : ℕ} (hs : 6672 ≤ s) :
    epeakE s 2460 < (1 + (8 / 3) * (2 / 3) ^ 2460) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2460

theorem dc_neg_of_ge_m2460 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2460)) / 16 + G / (64 * 3 ^ 2460))
        + epeakE s 2460)
    (hs : 6672 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2460

theorem threshold_m2461 : epeakE 6675 2461 < (1 + (8 / 3) * (2 / 3) ^ 2461) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6675) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6675) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6675 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2460) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2461) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2462) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2461) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2461 {s : ℕ} (hs : 6675 ≤ s) :
    epeakE s 2461 < (1 + (8 / 3) * (2 / 3) ^ 2461) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2461

theorem dc_neg_of_ge_m2461 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2461)) / 16 + G / (64 * 3 ^ 2461))
        + epeakE s 2461)
    (hs : 6675 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2461

theorem threshold_m2462 : epeakE 6678 2462 < (1 + (8 / 3) * (2 / 3) ^ 2462) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6678) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6678) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6678 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2461) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2462) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2463) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2462) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2462 {s : ℕ} (hs : 6678 ≤ s) :
    epeakE s 2462 < (1 + (8 / 3) * (2 / 3) ^ 2462) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2462

theorem dc_neg_of_ge_m2462 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2462)) / 16 + G / (64 * 3 ^ 2462))
        + epeakE s 2462)
    (hs : 6678 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2462

theorem threshold_m2463 : epeakE 6680 2463 < (1 + (8 / 3) * (2 / 3) ^ 2463) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6680) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6680) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6680 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2462) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2463) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2464) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2463) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2463 {s : ℕ} (hs : 6680 ≤ s) :
    epeakE s 2463 < (1 + (8 / 3) * (2 / 3) ^ 2463) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2463

theorem dc_neg_of_ge_m2463 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2463)) / 16 + G / (64 * 3 ^ 2463))
        + epeakE s 2463)
    (hs : 6680 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2463

end CollatzConjecture.EPeakDcThresholdsExt307
