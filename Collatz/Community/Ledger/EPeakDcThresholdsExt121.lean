import Collatz.Community.Ledger.EPeakDcThresholdsExt112

-- [lean-e] dc sign thresholds m=968..975 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt112 (Ext120 sibling-held at claim); proof uses
-- only epeakE + Ext2 lemmas. B-B0/P and fac/dc identification NOT
-- established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt121

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m968 : epeakE 2630 968 < (1 + (8 / 3) * (2 / 3) ^ 968) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2630) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2630) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2630 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 967) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 968) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 969) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 968) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m968 {s : ℕ} (hs : 2630 ≤ s) :
    epeakE s 968 < (1 + (8 / 3) * (2 / 3) ^ 968) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m968

theorem dc_neg_of_ge_m968 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 968)) / 16 + G / (64 * 3 ^ 968))
        + epeakE s 968)
    (hs : 2630 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m968


theorem threshold_m969 : epeakE 2632 969 < (1 + (8 / 3) * (2 / 3) ^ 969) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2632) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2632) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2632 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 968) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 969) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 970) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 969) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m969 {s : ℕ} (hs : 2632 ≤ s) :
    epeakE s 969 < (1 + (8 / 3) * (2 / 3) ^ 969) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m969

theorem dc_neg_of_ge_m969 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 969)) / 16 + G / (64 * 3 ^ 969))
        + epeakE s 969)
    (hs : 2632 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m969


theorem threshold_m970 : epeakE 2635 970 < (1 + (8 / 3) * (2 / 3) ^ 970) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2635) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2635) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2635 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 969) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 970) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 971) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 970) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m970 {s : ℕ} (hs : 2635 ≤ s) :
    epeakE s 970 < (1 + (8 / 3) * (2 / 3) ^ 970) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m970

theorem dc_neg_of_ge_m970 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 970)) / 16 + G / (64 * 3 ^ 970))
        + epeakE s 970)
    (hs : 2635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m970


theorem threshold_m971 : epeakE 2638 971 < (1 + (8 / 3) * (2 / 3) ^ 971) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2638) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2638) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2638 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 970) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 971) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 972) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 971) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m971 {s : ℕ} (hs : 2638 ≤ s) :
    epeakE s 971 < (1 + (8 / 3) * (2 / 3) ^ 971) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m971

theorem dc_neg_of_ge_m971 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 971)) / 16 + G / (64 * 3 ^ 971))
        + epeakE s 971)
    (hs : 2638 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m971


theorem threshold_m972 : epeakE 2641 972 < (1 + (8 / 3) * (2 / 3) ^ 972) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2641) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2641) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2641 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 971) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 972) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 973) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 972) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m972 {s : ℕ} (hs : 2641 ≤ s) :
    epeakE s 972 < (1 + (8 / 3) * (2 / 3) ^ 972) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m972

theorem dc_neg_of_ge_m972 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 972)) / 16 + G / (64 * 3 ^ 972))
        + epeakE s 972)
    (hs : 2641 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m972


theorem threshold_m973 : epeakE 2643 973 < (1 + (8 / 3) * (2 / 3) ^ 973) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2643) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2643) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2643 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 972) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 973) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 974) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 973) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m973 {s : ℕ} (hs : 2643 ≤ s) :
    epeakE s 973 < (1 + (8 / 3) * (2 / 3) ^ 973) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m973

theorem dc_neg_of_ge_m973 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 973)) / 16 + G / (64 * 3 ^ 973))
        + epeakE s 973)
    (hs : 2643 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m973


theorem threshold_m974 : epeakE 2646 974 < (1 + (8 / 3) * (2 / 3) ^ 974) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2646) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2646) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2646 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 973) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 974) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 975) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 974) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m974 {s : ℕ} (hs : 2646 ≤ s) :
    epeakE s 974 < (1 + (8 / 3) * (2 / 3) ^ 974) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m974

theorem dc_neg_of_ge_m974 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 974)) / 16 + G / (64 * 3 ^ 974))
        + epeakE s 974)
    (hs : 2646 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m974


theorem threshold_m975 : epeakE 2649 975 < (1 + (8 / 3) * (2 / 3) ^ 975) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2649) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2649) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2649 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 974) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 975) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 976) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 975) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m975 {s : ℕ} (hs : 2649 ≤ s) :
    epeakE s 975 < (1 + (8 / 3) * (2 / 3) ^ 975) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m975

theorem dc_neg_of_ge_m975 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 975)) / 16 + G / (64 * 3 ^ 975))
        + epeakE s 975)
    (hs : 2649 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m975


end CollatzConjecture.EPeakDcThresholdsExt121
