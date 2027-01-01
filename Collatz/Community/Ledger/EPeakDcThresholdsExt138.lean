import Collatz.Community.Ledger.EPeakDcThresholdsExt128

-- dc thresholds, importing landed Ext128. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt138

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1104 : epeakE 2998 1104 < (1 + (8 / 3) * (2 / 3) ^ 1104) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2998) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2998) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2998 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1103) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1104) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1105) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1104) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1104 {s : ℕ} (hs : 2998 ≤ s) :
    epeakE s 1104 < (1 + (8 / 3) * (2 / 3) ^ 1104) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1104
theorem dc_neg_of_ge_m1104 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1104)) / 16 + G / (64 * 3 ^ 1104)) + epeakE s 1104)
    (hs : 2998 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1104


theorem threshold_m1105 : epeakE 3001 1105 < (1 + (8 / 3) * (2 / 3) ^ 1105) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3001) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3001) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3001 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1104) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1105) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1106) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1105) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1105 {s : ℕ} (hs : 3001 ≤ s) :
    epeakE s 1105 < (1 + (8 / 3) * (2 / 3) ^ 1105) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1105
theorem dc_neg_of_ge_m1105 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1105)) / 16 + G / (64 * 3 ^ 1105)) + epeakE s 1105)
    (hs : 3001 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1105


theorem threshold_m1106 : epeakE 3004 1106 < (1 + (8 / 3) * (2 / 3) ^ 1106) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3004) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3004) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3004 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1105) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1106) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1107) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1106) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1106 {s : ℕ} (hs : 3004 ≤ s) :
    epeakE s 1106 < (1 + (8 / 3) * (2 / 3) ^ 1106) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1106
theorem dc_neg_of_ge_m1106 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1106)) / 16 + G / (64 * 3 ^ 1106)) + epeakE s 1106)
    (hs : 3004 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1106


theorem threshold_m1107 : epeakE 3006 1107 < (1 + (8 / 3) * (2 / 3) ^ 1107) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3006) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3006) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3006 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1106) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1107) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1108) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1107) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1107 {s : ℕ} (hs : 3006 ≤ s) :
    epeakE s 1107 < (1 + (8 / 3) * (2 / 3) ^ 1107) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1107
theorem dc_neg_of_ge_m1107 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1107)) / 16 + G / (64 * 3 ^ 1107)) + epeakE s 1107)
    (hs : 3006 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1107


theorem threshold_m1108 : epeakE 3009 1108 < (1 + (8 / 3) * (2 / 3) ^ 1108) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3009) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3009) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3009 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1107) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1108) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1109) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1108) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1108 {s : ℕ} (hs : 3009 ≤ s) :
    epeakE s 1108 < (1 + (8 / 3) * (2 / 3) ^ 1108) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1108
theorem dc_neg_of_ge_m1108 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1108)) / 16 + G / (64 * 3 ^ 1108)) + epeakE s 1108)
    (hs : 3009 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1108


theorem threshold_m1109 : epeakE 3012 1109 < (1 + (8 / 3) * (2 / 3) ^ 1109) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3012) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3012) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3012 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1108) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1109) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1110) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1109) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1109 {s : ℕ} (hs : 3012 ≤ s) :
    epeakE s 1109 < (1 + (8 / 3) * (2 / 3) ^ 1109) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1109
theorem dc_neg_of_ge_m1109 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1109)) / 16 + G / (64 * 3 ^ 1109)) + epeakE s 1109)
    (hs : 3012 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1109


theorem threshold_m1110 : epeakE 3014 1110 < (1 + (8 / 3) * (2 / 3) ^ 1110) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3014) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3014) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3014 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1109) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1110) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1111) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1110) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1110 {s : ℕ} (hs : 3014 ≤ s) :
    epeakE s 1110 < (1 + (8 / 3) * (2 / 3) ^ 1110) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1110
theorem dc_neg_of_ge_m1110 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1110)) / 16 + G / (64 * 3 ^ 1110)) + epeakE s 1110)
    (hs : 3014 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1110


theorem threshold_m1111 : epeakE 3017 1111 < (1 + (8 / 3) * (2 / 3) ^ 1111) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3017) = ((((108 / 125 : ℝ))) ^ 128) ^ 23 * (((108 / 125 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3017) = ((((2 / 3 : ℝ))) ^ 128) ^ 23 * (((2 / 3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3017 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1110) = ((((2 : ℝ))) ^ 128) ^ 8 * (((2 : ℝ))) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1111) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1112) = ((((3 : ℝ))) ^ 128) ^ 8 * (((3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1111) = ((((2 / 3 : ℝ))) ^ 128) ^ 8 * (((2 / 3 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1111 {s : ℕ} (hs : 3017 ≤ s) :
    epeakE s 1111 < (1 + (8 / 3) * (2 / 3) ^ 1111) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1111
theorem dc_neg_of_ge_m1111 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1111)) / 16 + G / (64 * 3 ^ 1111)) + epeakE s 1111)
    (hs : 3017 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1111


end CollatzConjecture.EPeakDcThresholdsExt138
