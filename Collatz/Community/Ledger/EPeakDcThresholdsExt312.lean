import Collatz.Community.Ledger.EPeakDcThresholdsExt302

-- [lean-e] dc sign thresholds m=2496..2503 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt302; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt312

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2496 : epeakE 6770 2496 < (1 + (8 / 3) * (2 / 3) ^ 2496) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6770) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6770) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6772) = (((2 : ℝ)) ^ 128) ^ 52 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2495) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2496) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2497) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2496) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2496 {s : ℕ} (hs : 6770 ≤ s) :
    epeakE s 2496 < (1 + (8 / 3) * (2 / 3) ^ 2496) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2496

theorem dc_neg_of_ge_m2496 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2496)) / 16 + G / (64 * 3 ^ 2496))
        + epeakE s 2496)
    (hs : 6770 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2496

theorem threshold_m2497 : epeakE 6773 2497 < (1 + (8 / 3) * (2 / 3) ^ 2497) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6773) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6773) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6775) = (((2 : ℝ)) ^ 128) ^ 52 * ((2 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2496) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2497) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2498) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2497) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2497 {s : ℕ} (hs : 6773 ≤ s) :
    epeakE s 2497 < (1 + (8 / 3) * (2 / 3) ^ 2497) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2497

theorem dc_neg_of_ge_m2497 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2497)) / 16 + G / (64 * 3 ^ 2497))
        + epeakE s 2497)
    (hs : 6773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2497

theorem threshold_m2498 : epeakE 6775 2498 < (1 + (8 / 3) * (2 / 3) ^ 2498) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6775) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6775) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6777) = (((2 : ℝ)) ^ 128) ^ 52 * ((2 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2497) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2498) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2499) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2498) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2498 {s : ℕ} (hs : 6775 ≤ s) :
    epeakE s 2498 < (1 + (8 / 3) * (2 / 3) ^ 2498) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2498

theorem dc_neg_of_ge_m2498 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2498)) / 16 + G / (64 * 3 ^ 2498))
        + epeakE s 2498)
    (hs : 6775 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2498

theorem threshold_m2499 : epeakE 6778 2499 < (1 + (8 / 3) * (2 / 3) ^ 2499) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6778) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6778) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6780) = (((2 : ℝ)) ^ 128) ^ 52 * ((2 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2498) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2499) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2500) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2499) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2499 {s : ℕ} (hs : 6778 ≤ s) :
    epeakE s 2499 < (1 + (8 / 3) * (2 / 3) ^ 2499) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2499

theorem dc_neg_of_ge_m2499 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2499)) / 16 + G / (64 * 3 ^ 2499))
        + epeakE s 2499)
    (hs : 6778 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2499

theorem threshold_m2500 : epeakE 6781 2500 < (1 + (8 / 3) * (2 / 3) ^ 2500) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6781) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6781) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6783) = (((2 : ℝ)) ^ 128) ^ 52 * ((2 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2499) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2500) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2501) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2500) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2500 {s : ℕ} (hs : 6781 ≤ s) :
    epeakE s 2500 < (1 + (8 / 3) * (2 / 3) ^ 2500) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2500

theorem dc_neg_of_ge_m2500 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2500)) / 16 + G / (64 * 3 ^ 2500))
        + epeakE s 2500)
    (hs : 6781 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2500

theorem threshold_m2501 : epeakE 6783 2501 < (1 + (8 / 3) * (2 / 3) ^ 2501) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6783) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6783) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6785) = (((2 : ℝ)) ^ 128) ^ 53 * ((2 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2500) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2501) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2502) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2501) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2501 {s : ℕ} (hs : 6783 ≤ s) :
    epeakE s 2501 < (1 + (8 / 3) * (2 / 3) ^ 2501) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2501

theorem dc_neg_of_ge_m2501 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2501)) / 16 + G / (64 * 3 ^ 2501))
        + epeakE s 2501)
    (hs : 6783 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2501

theorem threshold_m2502 : epeakE 6786 2502 < (1 + (8 / 3) * (2 / 3) ^ 2502) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6786) = (((108 / 125 : ℝ)) ^ 128) ^ 53 * ((108 / 125 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6786) = (((2 / 3 : ℝ)) ^ 128) ^ 53 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6788) = (((2 : ℝ)) ^ 128) ^ 53 * ((2 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2501) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2502) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2503) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2502) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2502 {s : ℕ} (hs : 6786 ≤ s) :
    epeakE s 2502 < (1 + (8 / 3) * (2 / 3) ^ 2502) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2502

theorem dc_neg_of_ge_m2502 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2502)) / 16 + G / (64 * 3 ^ 2502))
        + epeakE s 2502)
    (hs : 6786 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2502

theorem threshold_m2503 : epeakE 6789 2503 < (1 + (8 / 3) * (2 / 3) ^ 2503) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6789) = (((108 / 125 : ℝ)) ^ 128) ^ 53 * ((108 / 125 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6789) = (((2 / 3 : ℝ)) ^ 128) ^ 53 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6791) = (((2 : ℝ)) ^ 128) ^ 53 * ((2 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2502) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2503) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2504) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2503) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2503 {s : ℕ} (hs : 6789 ≤ s) :
    epeakE s 2503 < (1 + (8 / 3) * (2 / 3) ^ 2503) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2503

theorem dc_neg_of_ge_m2503 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2503)) / 16 + G / (64 * 3 ^ 2503))
        + epeakE s 2503)
    (hs : 6789 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2503

end CollatzConjecture.EPeakDcThresholdsExt312
