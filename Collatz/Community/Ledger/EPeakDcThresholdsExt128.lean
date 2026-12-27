import Collatz.Community.Ledger.EPeakDcThresholdsExt123

-- dc thresholds, importing landed Ext123. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt128

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1024 : epeakE 2781 1024 < (1 + (8 / 3) * (2 / 3) ^ 1024) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2781) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2781) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2781 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1023) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1024) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1025) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1024) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1024 {s : ℕ} (hs : 2781 ≤ s) :
    epeakE s 1024 < (1 + (8 / 3) * (2 / 3) ^ 1024) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1024
theorem dc_neg_of_ge_m1024 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1024)) / 16 + G / (64 * 3 ^ 1024)) + epeakE s 1024)
    (hs : 2781 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1024


theorem threshold_m1025 : epeakE 2784 1025 < (1 + (8 / 3) * (2 / 3) ^ 1025) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2784) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2784) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2784 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1024) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1025) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1026) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1025) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1025 {s : ℕ} (hs : 2784 ≤ s) :
    epeakE s 1025 < (1 + (8 / 3) * (2 / 3) ^ 1025) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1025
theorem dc_neg_of_ge_m1025 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1025)) / 16 + G / (64 * 3 ^ 1025)) + epeakE s 1025)
    (hs : 2784 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1025


theorem threshold_m1026 : epeakE 2787 1026 < (1 + (8 / 3) * (2 / 3) ^ 1026) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2787) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2787) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2787 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1025) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1026) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1027) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1026) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1026 {s : ℕ} (hs : 2787 ≤ s) :
    epeakE s 1026 < (1 + (8 / 3) * (2 / 3) ^ 1026) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1026
theorem dc_neg_of_ge_m1026 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1026)) / 16 + G / (64 * 3 ^ 1026)) + epeakE s 1026)
    (hs : 2787 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1026


theorem threshold_m1027 : epeakE 2790 1027 < (1 + (8 / 3) * (2 / 3) ^ 1027) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2790) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2790) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2790 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1026) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1027) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1028) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1027) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1027 {s : ℕ} (hs : 2790 ≤ s) :
    epeakE s 1027 < (1 + (8 / 3) * (2 / 3) ^ 1027) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1027
theorem dc_neg_of_ge_m1027 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1027)) / 16 + G / (64 * 3 ^ 1027)) + epeakE s 1027)
    (hs : 2790 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1027


theorem threshold_m1028 : epeakE 2792 1028 < (1 + (8 / 3) * (2 / 3) ^ 1028) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2792) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2792) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2792 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1027) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1028) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1029) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1028) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1028 {s : ℕ} (hs : 2792 ≤ s) :
    epeakE s 1028 < (1 + (8 / 3) * (2 / 3) ^ 1028) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1028
theorem dc_neg_of_ge_m1028 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1028)) / 16 + G / (64 * 3 ^ 1028)) + epeakE s 1028)
    (hs : 2792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1028


theorem threshold_m1029 : epeakE 2795 1029 < (1 + (8 / 3) * (2 / 3) ^ 1029) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2795) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2795) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2795 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1028) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1029) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1030) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1029) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1029 {s : ℕ} (hs : 2795 ≤ s) :
    epeakE s 1029 < (1 + (8 / 3) * (2 / 3) ^ 1029) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1029
theorem dc_neg_of_ge_m1029 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1029)) / 16 + G / (64 * 3 ^ 1029)) + epeakE s 1029)
    (hs : 2795 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1029


theorem threshold_m1030 : epeakE 2798 1030 < (1 + (8 / 3) * (2 / 3) ^ 1030) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2798) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2798) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2798 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1029) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1030) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1031) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1030) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1030 {s : ℕ} (hs : 2798 ≤ s) :
    epeakE s 1030 < (1 + (8 / 3) * (2 / 3) ^ 1030) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1030
theorem dc_neg_of_ge_m1030 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1030)) / 16 + G / (64 * 3 ^ 1030)) + epeakE s 1030)
    (hs : 2798 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1030


theorem threshold_m1031 : epeakE 2800 1031 < (1 + (8 / 3) * (2 / 3) ^ 1031) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2800) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2800) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2800 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1030) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1031) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1032) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1031) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1031 {s : ℕ} (hs : 2800 ≤ s) :
    epeakE s 1031 < (1 + (8 / 3) * (2 / 3) ^ 1031) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1031
theorem dc_neg_of_ge_m1031 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1031)) / 16 + G / (64 * 3 ^ 1031)) + epeakE s 1031)
    (hs : 2800 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1031


end CollatzConjecture.EPeakDcThresholdsExt128
