import Collatz.Community.Ledger.EPeakDcThresholdsExt257

-- [lean-e] dc sign thresholds m=2096..2103 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt257; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt262

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2096 : epeakE 5686 2096 < (1 + (8 / 3) * (2 / 3) ^ 2096) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5686) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5686) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5686 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2095) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2096) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2097) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2096) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2096 {s : ℕ} (hs : 5686 ≤ s) :
    epeakE s 2096 < (1 + (8 / 3) * (2 / 3) ^ 2096) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2096

theorem dc_neg_of_ge_m2096 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2096)) / 16 + G / (64 * 3 ^ 2096))
        + epeakE s 2096)
    (hs : 5686 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2096


theorem threshold_m2097 : epeakE 5689 2097 < (1 + (8 / 3) * (2 / 3) ^ 2097) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5689) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5689) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5689 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2096) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2097) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2098) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2097) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2097 {s : ℕ} (hs : 5689 ≤ s) :
    epeakE s 2097 < (1 + (8 / 3) * (2 / 3) ^ 2097) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2097

theorem dc_neg_of_ge_m2097 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2097)) / 16 + G / (64 * 3 ^ 2097))
        + epeakE s 2097)
    (hs : 5689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2097


theorem threshold_m2098 : epeakE 5691 2098 < (1 + (8 / 3) * (2 / 3) ^ 2098) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5691) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5691) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5691 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2097) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2098) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2099) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2098) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2098 {s : ℕ} (hs : 5691 ≤ s) :
    epeakE s 2098 < (1 + (8 / 3) * (2 / 3) ^ 2098) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2098

theorem dc_neg_of_ge_m2098 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2098)) / 16 + G / (64 * 3 ^ 2098))
        + epeakE s 2098)
    (hs : 5691 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2098


theorem threshold_m2099 : epeakE 5694 2099 < (1 + (8 / 3) * (2 / 3) ^ 2099) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5694) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5694) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5694 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2098) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2099) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2100) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2099) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2099 {s : ℕ} (hs : 5694 ≤ s) :
    epeakE s 2099 < (1 + (8 / 3) * (2 / 3) ^ 2099) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2099

theorem dc_neg_of_ge_m2099 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2099)) / 16 + G / (64 * 3 ^ 2099))
        + epeakE s 2099)
    (hs : 5694 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2099


theorem threshold_m2100 : epeakE 5697 2100 < (1 + (8 / 3) * (2 / 3) ^ 2100) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5697) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5697) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5697 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2099) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2100) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2101) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2100) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2100 {s : ℕ} (hs : 5697 ≤ s) :
    epeakE s 2100 < (1 + (8 / 3) * (2 / 3) ^ 2100) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2100

theorem dc_neg_of_ge_m2100 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2100)) / 16 + G / (64 * 3 ^ 2100))
        + epeakE s 2100)
    (hs : 5697 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2100


theorem threshold_m2101 : epeakE 5700 2101 < (1 + (8 / 3) * (2 / 3) ^ 2101) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5700) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5700) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5700 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2100) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2101) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2102) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2101) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2101 {s : ℕ} (hs : 5700 ≤ s) :
    epeakE s 2101 < (1 + (8 / 3) * (2 / 3) ^ 2101) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2101

theorem dc_neg_of_ge_m2101 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2101)) / 16 + G / (64 * 3 ^ 2101))
        + epeakE s 2101)
    (hs : 5700 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2101


theorem threshold_m2102 : epeakE 5702 2102 < (1 + (8 / 3) * (2 / 3) ^ 2102) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5702) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5702) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5702 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2101) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2102) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2103) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2102) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2102 {s : ℕ} (hs : 5702 ≤ s) :
    epeakE s 2102 < (1 + (8 / 3) * (2 / 3) ^ 2102) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2102

theorem dc_neg_of_ge_m2102 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2102)) / 16 + G / (64 * 3 ^ 2102))
        + epeakE s 2102)
    (hs : 5702 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2102


theorem threshold_m2103 : epeakE 5705 2103 < (1 + (8 / 3) * (2 / 3) ^ 2103) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5705) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5705) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5705 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2102) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2103) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2104) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2103) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2103 {s : ℕ} (hs : 5705 ≤ s) :
    epeakE s 2103 < (1 + (8 / 3) * (2 / 3) ^ 2103) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2103

theorem dc_neg_of_ge_m2103 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2103)) / 16 + G / (64 * 3 ^ 2103))
        + epeakE s 2103)
    (hs : 5705 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2103


end CollatzConjecture.EPeakDcThresholdsExt262
