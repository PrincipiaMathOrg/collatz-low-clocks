import Collatz.Community.Ledger.EPeakDcThresholdsExt292

-- dc thresholds, importing landed Ext292. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt299

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2392 : epeakE 6488 2392 < (1 + (8 / 3) * (2 / 3) ^ 2392) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6488) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6488) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6488 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2391) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2392) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2393) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2392) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2392 {s : ℕ} (hs : 6488 ≤ s) :
    epeakE s 2392 < (1 + (8 / 3) * (2 / 3) ^ 2392) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2392
theorem dc_neg_of_ge_m2392 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2392)) / 16 + G / (64 * 3 ^ 2392)) + epeakE s 2392)
    (hs : 6488 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2392


theorem threshold_m2393 : epeakE 6491 2393 < (1 + (8 / 3) * (2 / 3) ^ 2393) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6491) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6491) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6491 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2392) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2393) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2394) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2393) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2393 {s : ℕ} (hs : 6491 ≤ s) :
    epeakE s 2393 < (1 + (8 / 3) * (2 / 3) ^ 2393) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2393
theorem dc_neg_of_ge_m2393 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2393)) / 16 + G / (64 * 3 ^ 2393)) + epeakE s 2393)
    (hs : 6491 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2393


theorem threshold_m2394 : epeakE 6493 2394 < (1 + (8 / 3) * (2 / 3) ^ 2394) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6493) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6493) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6493 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2393) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2394) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2395) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2394) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2394 {s : ℕ} (hs : 6493 ≤ s) :
    epeakE s 2394 < (1 + (8 / 3) * (2 / 3) ^ 2394) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2394
theorem dc_neg_of_ge_m2394 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2394)) / 16 + G / (64 * 3 ^ 2394)) + epeakE s 2394)
    (hs : 6493 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2394


theorem threshold_m2395 : epeakE 6496 2395 < (1 + (8 / 3) * (2 / 3) ^ 2395) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6496) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6496) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6496 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2394) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2395) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2396) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2395) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2395 {s : ℕ} (hs : 6496 ≤ s) :
    epeakE s 2395 < (1 + (8 / 3) * (2 / 3) ^ 2395) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2395
theorem dc_neg_of_ge_m2395 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2395)) / 16 + G / (64 * 3 ^ 2395)) + epeakE s 2395)
    (hs : 6496 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2395


theorem threshold_m2396 : epeakE 6499 2396 < (1 + (8 / 3) * (2 / 3) ^ 2396) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6499) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6499) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6499 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2395) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2396) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2397) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2396) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2396 {s : ℕ} (hs : 6499 ≤ s) :
    epeakE s 2396 < (1 + (8 / 3) * (2 / 3) ^ 2396) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2396
theorem dc_neg_of_ge_m2396 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2396)) / 16 + G / (64 * 3 ^ 2396)) + epeakE s 2396)
    (hs : 6499 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2396


theorem threshold_m2397 : epeakE 6502 2397 < (1 + (8 / 3) * (2 / 3) ^ 2397) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6502) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6502) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6502 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2396) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2397) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2398) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2397) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2397 {s : ℕ} (hs : 6502 ≤ s) :
    epeakE s 2397 < (1 + (8 / 3) * (2 / 3) ^ 2397) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2397
theorem dc_neg_of_ge_m2397 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2397)) / 16 + G / (64 * 3 ^ 2397)) + epeakE s 2397)
    (hs : 6502 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2397


theorem threshold_m2398 : epeakE 6504 2398 < (1 + (8 / 3) * (2 / 3) ^ 2398) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6504) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6504) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6504 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2397) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2398) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2399) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2398) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2398 {s : ℕ} (hs : 6504 ≤ s) :
    epeakE s 2398 < (1 + (8 / 3) * (2 / 3) ^ 2398) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2398
theorem dc_neg_of_ge_m2398 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2398)) / 16 + G / (64 * 3 ^ 2398)) + epeakE s 2398)
    (hs : 6504 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2398


theorem threshold_m2399 : epeakE 6507 2399 < (1 + (8 / 3) * (2 / 3) ^ 2399) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6507) = ((((108 / 125 : ℝ))) ^ 128) ^ 50 * (((108 / 125 : ℝ))) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6507) = ((((2 / 3 : ℝ))) ^ 128) ^ 50 * (((2 / 3 : ℝ))) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6507 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2398) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2399) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2400) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2399) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2399 {s : ℕ} (hs : 6507 ≤ s) :
    epeakE s 2399 < (1 + (8 / 3) * (2 / 3) ^ 2399) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2399
theorem dc_neg_of_ge_m2399 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2399)) / 16 + G / (64 * 3 ^ 2399)) + epeakE s 2399)
    (hs : 6507 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2399


end CollatzConjecture.EPeakDcThresholdsExt299
