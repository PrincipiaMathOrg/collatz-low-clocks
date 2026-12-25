import Collatz.Community.Ledger.EPeakDcThresholdsExt246

-- [lean-e] dc sign thresholds m=2056..2063 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt246; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt257

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2056 : epeakE 5578 2056 < (1 + (8 / 3) * (2 / 3) ^ 2056) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5578) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5578) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5578 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2055) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2056) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2057) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2056) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2056 {s : ℕ} (hs : 5578 ≤ s) :
    epeakE s 2056 < (1 + (8 / 3) * (2 / 3) ^ 2056) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2056

theorem dc_neg_of_ge_m2056 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2056)) / 16 + G / (64 * 3 ^ 2056))
        + epeakE s 2056)
    (hs : 5578 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2056


theorem threshold_m2057 : epeakE 5580 2057 < (1 + (8 / 3) * (2 / 3) ^ 2057) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5580) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5580) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5580 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2056) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2057) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2058) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2057) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2057 {s : ℕ} (hs : 5580 ≤ s) :
    epeakE s 2057 < (1 + (8 / 3) * (2 / 3) ^ 2057) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2057

theorem dc_neg_of_ge_m2057 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2057)) / 16 + G / (64 * 3 ^ 2057))
        + epeakE s 2057)
    (hs : 5580 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2057


theorem threshold_m2058 : epeakE 5583 2058 < (1 + (8 / 3) * (2 / 3) ^ 2058) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5583) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5583) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5583 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2057) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2058) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2059) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2058) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2058 {s : ℕ} (hs : 5583 ≤ s) :
    epeakE s 2058 < (1 + (8 / 3) * (2 / 3) ^ 2058) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2058

theorem dc_neg_of_ge_m2058 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2058)) / 16 + G / (64 * 3 ^ 2058))
        + epeakE s 2058)
    (hs : 5583 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2058


theorem threshold_m2059 : epeakE 5586 2059 < (1 + (8 / 3) * (2 / 3) ^ 2059) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5586) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5586) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5586 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2058) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2059) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2060) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2059) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2059 {s : ℕ} (hs : 5586 ≤ s) :
    epeakE s 2059 < (1 + (8 / 3) * (2 / 3) ^ 2059) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2059

theorem dc_neg_of_ge_m2059 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2059)) / 16 + G / (64 * 3 ^ 2059))
        + epeakE s 2059)
    (hs : 5586 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2059


theorem threshold_m2060 : epeakE 5588 2060 < (1 + (8 / 3) * (2 / 3) ^ 2060) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5588) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5588) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5588 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2059) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2060) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2061) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2060) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2060 {s : ℕ} (hs : 5588 ≤ s) :
    epeakE s 2060 < (1 + (8 / 3) * (2 / 3) ^ 2060) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2060

theorem dc_neg_of_ge_m2060 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2060)) / 16 + G / (64 * 3 ^ 2060))
        + epeakE s 2060)
    (hs : 5588 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2060


theorem threshold_m2061 : epeakE 5591 2061 < (1 + (8 / 3) * (2 / 3) ^ 2061) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5591) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5591) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5591 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2060) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2061) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2062) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2061) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2061 {s : ℕ} (hs : 5591 ≤ s) :
    epeakE s 2061 < (1 + (8 / 3) * (2 / 3) ^ 2061) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2061

theorem dc_neg_of_ge_m2061 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2061)) / 16 + G / (64 * 3 ^ 2061))
        + epeakE s 2061)
    (hs : 5591 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2061


theorem threshold_m2062 : epeakE 5594 2062 < (1 + (8 / 3) * (2 / 3) ^ 2062) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5594) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5594) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5594 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2061) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2062) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2063) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2062) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2062 {s : ℕ} (hs : 5594 ≤ s) :
    epeakE s 2062 < (1 + (8 / 3) * (2 / 3) ^ 2062) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2062

theorem dc_neg_of_ge_m2062 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2062)) / 16 + G / (64 * 3 ^ 2062))
        + epeakE s 2062)
    (hs : 5594 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2062


theorem threshold_m2063 : epeakE 5597 2063 < (1 + (8 / 3) * (2 / 3) ^ 2063) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5597) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5597) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5597 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2062) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2063) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2064) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2063) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2063 {s : ℕ} (hs : 5597 ≤ s) :
    epeakE s 2063 < (1 + (8 / 3) * (2 / 3) ^ 2063) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2063

theorem dc_neg_of_ge_m2063 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2063)) / 16 + G / (64 * 3 ^ 2063))
        + epeakE s 2063)
    (hs : 5597 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2063


end CollatzConjecture.EPeakDcThresholdsExt257
