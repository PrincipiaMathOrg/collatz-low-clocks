import Collatz.Community.Ledger.EPeakDcThresholdsExt180

-- [lean-e] dc sign thresholds m=1584..1591 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt180; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt198

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1584 : epeakE 4299 1584 < (1 + (8 / 3) * (2 / 3) ^ 1584) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4299) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4299) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4299 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1583) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1584) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1585) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1584) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1584 {s : ℕ} (hs : 4299 ≤ s) :
    epeakE s 1584 < (1 + (8 / 3) * (2 / 3) ^ 1584) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1584

theorem dc_neg_of_ge_m1584 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1584)) / 16 + G / (64 * 3 ^ 1584))
        + epeakE s 1584)
    (hs : 4299 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1584


theorem threshold_m1585 : epeakE 4301 1585 < (1 + (8 / 3) * (2 / 3) ^ 1585) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4301) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4301) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4301 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1584) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1585) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1586) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1585) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1585 {s : ℕ} (hs : 4301 ≤ s) :
    epeakE s 1585 < (1 + (8 / 3) * (2 / 3) ^ 1585) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1585

theorem dc_neg_of_ge_m1585 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1585)) / 16 + G / (64 * 3 ^ 1585))
        + epeakE s 1585)
    (hs : 4301 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1585


theorem threshold_m1586 : epeakE 4304 1586 < (1 + (8 / 3) * (2 / 3) ^ 1586) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4304) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4304) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4304 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1585) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1586) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1587) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1586) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1586 {s : ℕ} (hs : 4304 ≤ s) :
    epeakE s 1586 < (1 + (8 / 3) * (2 / 3) ^ 1586) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1586

theorem dc_neg_of_ge_m1586 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1586)) / 16 + G / (64 * 3 ^ 1586))
        + epeakE s 1586)
    (hs : 4304 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1586


theorem threshold_m1587 : epeakE 4307 1587 < (1 + (8 / 3) * (2 / 3) ^ 1587) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4307) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4307) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4307 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1586) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1587) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1588) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1587) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1587 {s : ℕ} (hs : 4307 ≤ s) :
    epeakE s 1587 < (1 + (8 / 3) * (2 / 3) ^ 1587) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1587

theorem dc_neg_of_ge_m1587 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1587)) / 16 + G / (64 * 3 ^ 1587))
        + epeakE s 1587)
    (hs : 4307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1587


theorem threshold_m1588 : epeakE 4310 1588 < (1 + (8 / 3) * (2 / 3) ^ 1588) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4310) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4310) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4310 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1587) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1588) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1589) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1588) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1588 {s : ℕ} (hs : 4310 ≤ s) :
    epeakE s 1588 < (1 + (8 / 3) * (2 / 3) ^ 1588) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1588

theorem dc_neg_of_ge_m1588 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1588)) / 16 + G / (64 * 3 ^ 1588))
        + epeakE s 1588)
    (hs : 4310 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1588


theorem threshold_m1589 : epeakE 4312 1589 < (1 + (8 / 3) * (2 / 3) ^ 1589) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4312) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4312) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4312 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1588) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1589) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1590) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1589) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1589 {s : ℕ} (hs : 4312 ≤ s) :
    epeakE s 1589 < (1 + (8 / 3) * (2 / 3) ^ 1589) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1589

theorem dc_neg_of_ge_m1589 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1589)) / 16 + G / (64 * 3 ^ 1589))
        + epeakE s 1589)
    (hs : 4312 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1589


theorem threshold_m1590 : epeakE 4315 1590 < (1 + (8 / 3) * (2 / 3) ^ 1590) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4315) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4315) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4315 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1589) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1590) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1591) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1590) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1590 {s : ℕ} (hs : 4315 ≤ s) :
    epeakE s 1590 < (1 + (8 / 3) * (2 / 3) ^ 1590) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1590

theorem dc_neg_of_ge_m1590 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1590)) / 16 + G / (64 * 3 ^ 1590))
        + epeakE s 1590)
    (hs : 4315 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1590


theorem threshold_m1591 : epeakE 4318 1591 < (1 + (8 / 3) * (2 / 3) ^ 1591) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4318) = (((108 / 125 : ℝ)) ^ 128) ^ 33 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4318) = (((2 / 3 : ℝ)) ^ 128) ^ 33 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4318 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1590) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1591) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1592) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1591) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1591 {s : ℕ} (hs : 4318 ≤ s) :
    epeakE s 1591 < (1 + (8 / 3) * (2 / 3) ^ 1591) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1591

theorem dc_neg_of_ge_m1591 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1591)) / 16 + G / (64 * 3 ^ 1591))
        + epeakE s 1591)
    (hs : 4318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1591


end CollatzConjecture.EPeakDcThresholdsExt198
