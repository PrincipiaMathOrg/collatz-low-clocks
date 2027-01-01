import Collatz.Community.Ledger.EPeakDcThresholdsExt299

-- dc thresholds, importing landed Ext299. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt311

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2488 : epeakE 6748 2488 < (1 + (8 / 3) * (2 / 3) ^ 2488) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6748) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6748) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6748 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2487) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2488) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2489) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2488) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2488 {s : ℕ} (hs : 6748 ≤ s) :
    epeakE s 2488 < (1 + (8 / 3) * (2 / 3) ^ 2488) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2488
theorem dc_neg_of_ge_m2488 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2488)) / 16 + G / (64 * 3 ^ 2488)) + epeakE s 2488)
    (hs : 6748 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2488


theorem threshold_m2489 : epeakE 6751 2489 < (1 + (8 / 3) * (2 / 3) ^ 2489) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6751) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6751) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6751 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2488) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2489) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2490) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2489) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2489 {s : ℕ} (hs : 6751 ≤ s) :
    epeakE s 2489 < (1 + (8 / 3) * (2 / 3) ^ 2489) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2489
theorem dc_neg_of_ge_m2489 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2489)) / 16 + G / (64 * 3 ^ 2489)) + epeakE s 2489)
    (hs : 6751 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2489


theorem threshold_m2490 : epeakE 6754 2490 < (1 + (8 / 3) * (2 / 3) ^ 2490) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6754) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6754) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6754 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2489) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2490) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2491) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2490) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2490 {s : ℕ} (hs : 6754 ≤ s) :
    epeakE s 2490 < (1 + (8 / 3) * (2 / 3) ^ 2490) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2490
theorem dc_neg_of_ge_m2490 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2490)) / 16 + G / (64 * 3 ^ 2490)) + epeakE s 2490)
    (hs : 6754 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2490


theorem threshold_m2491 : epeakE 6756 2491 < (1 + (8 / 3) * (2 / 3) ^ 2491) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6756) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6756) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6756 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2490) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2491) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2492) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2491) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2491 {s : ℕ} (hs : 6756 ≤ s) :
    epeakE s 2491 < (1 + (8 / 3) * (2 / 3) ^ 2491) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2491
theorem dc_neg_of_ge_m2491 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2491)) / 16 + G / (64 * 3 ^ 2491)) + epeakE s 2491)
    (hs : 6756 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2491


theorem threshold_m2492 : epeakE 6759 2492 < (1 + (8 / 3) * (2 / 3) ^ 2492) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6759) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6759) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6759 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2491) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2492) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2493) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2492) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2492 {s : ℕ} (hs : 6759 ≤ s) :
    epeakE s 2492 < (1 + (8 / 3) * (2 / 3) ^ 2492) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2492
theorem dc_neg_of_ge_m2492 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2492)) / 16 + G / (64 * 3 ^ 2492)) + epeakE s 2492)
    (hs : 6759 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2492


theorem threshold_m2493 : epeakE 6762 2493 < (1 + (8 / 3) * (2 / 3) ^ 2493) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6762) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6762) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6762 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2492) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2493) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2494) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2493) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2493 {s : ℕ} (hs : 6762 ≤ s) :
    epeakE s 2493 < (1 + (8 / 3) * (2 / 3) ^ 2493) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2493
theorem dc_neg_of_ge_m2493 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2493)) / 16 + G / (64 * 3 ^ 2493)) + epeakE s 2493)
    (hs : 6762 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2493


theorem threshold_m2494 : epeakE 6764 2494 < (1 + (8 / 3) * (2 / 3) ^ 2494) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6764) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6764) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6764 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2493) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2494) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2495) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2494) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2494 {s : ℕ} (hs : 6764 ≤ s) :
    epeakE s 2494 < (1 + (8 / 3) * (2 / 3) ^ 2494) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2494
theorem dc_neg_of_ge_m2494 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2494)) / 16 + G / (64 * 3 ^ 2494)) + epeakE s 2494)
    (hs : 6764 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2494


theorem threshold_m2495 : epeakE 6767 2495 < (1 + (8 / 3) * (2 / 3) ^ 2495) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6767) = ((((108 / 125 : ℝ))) ^ 128) ^ 52 * (((108 / 125 : ℝ))) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6767) = ((((2 / 3 : ℝ))) ^ 128) ^ 52 * (((2 / 3 : ℝ))) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6767 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2494) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2495) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2496) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2495) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2495 {s : ℕ} (hs : 6767 ≤ s) :
    epeakE s 2495 < (1 + (8 / 3) * (2 / 3) ^ 2495) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2495
theorem dc_neg_of_ge_m2495 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2495)) / 16 + G / (64 * 3 ^ 2495)) + epeakE s 2495)
    (hs : 6767 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2495


end CollatzConjecture.EPeakDcThresholdsExt311
