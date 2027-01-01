import Collatz.Community.Ledger.EPeakDcThresholdsExt246

-- [lean-e] dc sign thresholds m=2048..2055 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt246; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt256

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2048 : epeakE 5556 2048 < (1 + (8 / 3) * (2 / 3) ^ 2048) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5556) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5556) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5556 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2047) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2048) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2049) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2048) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2048 {s : ℕ} (hs : 5556 ≤ s) :
    epeakE s 2048 < (1 + (8 / 3) * (2 / 3) ^ 2048) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2048

theorem dc_neg_of_ge_m2048 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2048)) / 16 + G / (64 * 3 ^ 2048))
        + epeakE s 2048)
    (hs : 5556 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2048


theorem threshold_m2049 : epeakE 5559 2049 < (1 + (8 / 3) * (2 / 3) ^ 2049) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5559) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5559) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5559 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2048) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2049) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2050) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2049) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2049 {s : ℕ} (hs : 5559 ≤ s) :
    epeakE s 2049 < (1 + (8 / 3) * (2 / 3) ^ 2049) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2049

theorem dc_neg_of_ge_m2049 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2049)) / 16 + G / (64 * 3 ^ 2049))
        + epeakE s 2049)
    (hs : 5559 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2049


theorem threshold_m2050 : epeakE 5561 2050 < (1 + (8 / 3) * (2 / 3) ^ 2050) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5561) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5561) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5561 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2049) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2050) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2051) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2050) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2050 {s : ℕ} (hs : 5561 ≤ s) :
    epeakE s 2050 < (1 + (8 / 3) * (2 / 3) ^ 2050) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2050

theorem dc_neg_of_ge_m2050 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2050)) / 16 + G / (64 * 3 ^ 2050))
        + epeakE s 2050)
    (hs : 5561 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2050


theorem threshold_m2051 : epeakE 5564 2051 < (1 + (8 / 3) * (2 / 3) ^ 2051) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5564) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5564) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5564 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2050) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2051) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2052) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2051) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2051 {s : ℕ} (hs : 5564 ≤ s) :
    epeakE s 2051 < (1 + (8 / 3) * (2 / 3) ^ 2051) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2051

theorem dc_neg_of_ge_m2051 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2051)) / 16 + G / (64 * 3 ^ 2051))
        + epeakE s 2051)
    (hs : 5564 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2051


theorem threshold_m2052 : epeakE 5567 2052 < (1 + (8 / 3) * (2 / 3) ^ 2052) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5567) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5567) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5567 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2051) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2052) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2053) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2052) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2052 {s : ℕ} (hs : 5567 ≤ s) :
    epeakE s 2052 < (1 + (8 / 3) * (2 / 3) ^ 2052) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2052

theorem dc_neg_of_ge_m2052 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2052)) / 16 + G / (64 * 3 ^ 2052))
        + epeakE s 2052)
    (hs : 5567 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2052


theorem threshold_m2053 : epeakE 5570 2053 < (1 + (8 / 3) * (2 / 3) ^ 2053) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5570) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5570) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5570 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2052) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2053) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2054) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2053) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2053 {s : ℕ} (hs : 5570 ≤ s) :
    epeakE s 2053 < (1 + (8 / 3) * (2 / 3) ^ 2053) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2053

theorem dc_neg_of_ge_m2053 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2053)) / 16 + G / (64 * 3 ^ 2053))
        + epeakE s 2053)
    (hs : 5570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2053


theorem threshold_m2054 : epeakE 5572 2054 < (1 + (8 / 3) * (2 / 3) ^ 2054) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5572) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5572) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5572 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2053) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2054) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2055) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2054) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2054 {s : ℕ} (hs : 5572 ≤ s) :
    epeakE s 2054 < (1 + (8 / 3) * (2 / 3) ^ 2054) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2054

theorem dc_neg_of_ge_m2054 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2054)) / 16 + G / (64 * 3 ^ 2054))
        + epeakE s 2054)
    (hs : 5572 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2054


theorem threshold_m2055 : epeakE 5575 2055 < (1 + (8 / 3) * (2 / 3) ^ 2055) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5575) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5575) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5575 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2054) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2055) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2056) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2055) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2055 {s : ℕ} (hs : 5575 ≤ s) :
    epeakE s 2055 < (1 + (8 / 3) * (2 / 3) ^ 2055) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2055

theorem dc_neg_of_ge_m2055 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2055)) / 16 + G / (64 * 3 ^ 2055))
        + epeakE s 2055)
    (hs : 5575 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2055


end CollatzConjecture.EPeakDcThresholdsExt256
