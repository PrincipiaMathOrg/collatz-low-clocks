import Collatz.Community.Ledger.EPeakDcThresholdsExt284

-- [lean-e] dc sign thresholds m=2416..2423 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt284; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt302

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2416 : epeakE 6553 2416 < (1 + (8 / 3) * (2 / 3) ^ 2416) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6553) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6553) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6555) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2415) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2416) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2417) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2416) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2416 {s : ℕ} (hs : 6553 ≤ s) :
    epeakE s 2416 < (1 + (8 / 3) * (2 / 3) ^ 2416) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2416

theorem dc_neg_of_ge_m2416 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2416)) / 16 + G / (64 * 3 ^ 2416))
        + epeakE s 2416)
    (hs : 6553 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2416

theorem threshold_m2417 : epeakE 6556 2417 < (1 + (8 / 3) * (2 / 3) ^ 2417) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6556) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6556) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6558) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2416) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2417) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2418) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2417) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2417 {s : ℕ} (hs : 6556 ≤ s) :
    epeakE s 2417 < (1 + (8 / 3) * (2 / 3) ^ 2417) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2417

theorem dc_neg_of_ge_m2417 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2417)) / 16 + G / (64 * 3 ^ 2417))
        + epeakE s 2417)
    (hs : 6556 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2417

theorem threshold_m2418 : epeakE 6558 2418 < (1 + (8 / 3) * (2 / 3) ^ 2418) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6558) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6558) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6560) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2417) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2418) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2419) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2418) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2418 {s : ℕ} (hs : 6558 ≤ s) :
    epeakE s 2418 < (1 + (8 / 3) * (2 / 3) ^ 2418) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2418

theorem dc_neg_of_ge_m2418 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2418)) / 16 + G / (64 * 3 ^ 2418))
        + epeakE s 2418)
    (hs : 6558 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2418

theorem threshold_m2419 : epeakE 6561 2419 < (1 + (8 / 3) * (2 / 3) ^ 2419) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6561) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6561) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6563) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2418) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2419) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2420) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2419) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2419 {s : ℕ} (hs : 6561 ≤ s) :
    epeakE s 2419 < (1 + (8 / 3) * (2 / 3) ^ 2419) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2419

theorem dc_neg_of_ge_m2419 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2419)) / 16 + G / (64 * 3 ^ 2419))
        + epeakE s 2419)
    (hs : 6561 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2419

theorem threshold_m2420 : epeakE 6564 2420 < (1 + (8 / 3) * (2 / 3) ^ 2420) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6564) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6564) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6566) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2419) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2420) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2421) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2420) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2420 {s : ℕ} (hs : 6564 ≤ s) :
    epeakE s 2420 < (1 + (8 / 3) * (2 / 3) ^ 2420) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2420

theorem dc_neg_of_ge_m2420 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2420)) / 16 + G / (64 * 3 ^ 2420))
        + epeakE s 2420)
    (hs : 6564 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2420

theorem threshold_m2421 : epeakE 6567 2421 < (1 + (8 / 3) * (2 / 3) ^ 2421) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6567) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6567) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6569) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2420) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2421) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2422) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2421) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2421 {s : ℕ} (hs : 6567 ≤ s) :
    epeakE s 2421 < (1 + (8 / 3) * (2 / 3) ^ 2421) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2421

theorem dc_neg_of_ge_m2421 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2421)) / 16 + G / (64 * 3 ^ 2421))
        + epeakE s 2421)
    (hs : 6567 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2421

theorem threshold_m2422 : epeakE 6569 2422 < (1 + (8 / 3) * (2 / 3) ^ 2422) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6569) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6569) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6571) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2421) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2422) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2423) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2422) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2422 {s : ℕ} (hs : 6569 ≤ s) :
    epeakE s 2422 < (1 + (8 / 3) * (2 / 3) ^ 2422) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2422

theorem dc_neg_of_ge_m2422 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2422)) / 16 + G / (64 * 3 ^ 2422))
        + epeakE s 2422)
    (hs : 6569 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2422

theorem threshold_m2423 : epeakE 6572 2423 < (1 + (8 / 3) * (2 / 3) ^ 2423) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6572) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6572) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6574) = (((2 : ℝ)) ^ 128) ^ 51 * ((2 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2422) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2423) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2424) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2423) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2423 {s : ℕ} (hs : 6572 ≤ s) :
    epeakE s 2423 < (1 + (8 / 3) * (2 / 3) ^ 2423) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2423

theorem dc_neg_of_ge_m2423 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2423)) / 16 + G / (64 * 3 ^ 2423))
        + epeakE s 2423)
    (hs : 6572 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2423

end CollatzConjecture.EPeakDcThresholdsExt302
