import Collatz.Community.Ledger.EPeakDcThresholdsExt124

/- [lean-e] dc sign thresholds m=1120..1127 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt124 (Ext139 not yet landed; proof uses only epeakE + Ext2 lemmas, as in Ext130).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt140

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1120 : epeakE 3042 1120 < (1 + (8 / 3) * (2 / 3) ^ 1120) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3042) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3042) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3042 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1119) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1120) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1121) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1120) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1120 {s : ℕ} (hs : 3042 ≤ s) :
    epeakE s 1120 < (1 + (8 / 3) * (2 / 3) ^ 1120) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1120

theorem dc_neg_of_ge_m1120 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1120)) / 16 + G / (64 * 3 ^ 1120))
        + epeakE s 1120)
    (hs : 3042 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1120

theorem threshold_m1121 : epeakE 3044 1121 < (1 + (8 / 3) * (2 / 3) ^ 1121) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3044) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3044) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3044 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1120) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1121) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1122) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1121) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1121 {s : ℕ} (hs : 3044 ≤ s) :
    epeakE s 1121 < (1 + (8 / 3) * (2 / 3) ^ 1121) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1121

theorem dc_neg_of_ge_m1121 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1121)) / 16 + G / (64 * 3 ^ 1121))
        + epeakE s 1121)
    (hs : 3044 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1121

theorem threshold_m1122 : epeakE 3047 1122 < (1 + (8 / 3) * (2 / 3) ^ 1122) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3047) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3047) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3047 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1121) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1122) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1123) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1122) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1122 {s : ℕ} (hs : 3047 ≤ s) :
    epeakE s 1122 < (1 + (8 / 3) * (2 / 3) ^ 1122) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1122

theorem dc_neg_of_ge_m1122 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1122)) / 16 + G / (64 * 3 ^ 1122))
        + epeakE s 1122)
    (hs : 3047 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1122

theorem threshold_m1123 : epeakE 3050 1123 < (1 + (8 / 3) * (2 / 3) ^ 1123) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3050) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3050) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3050 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1122) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1123) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1124) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1123) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1123 {s : ℕ} (hs : 3050 ≤ s) :
    epeakE s 1123 < (1 + (8 / 3) * (2 / 3) ^ 1123) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1123

theorem dc_neg_of_ge_m1123 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1123)) / 16 + G / (64 * 3 ^ 1123))
        + epeakE s 1123)
    (hs : 3050 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1123

theorem threshold_m1124 : epeakE 3052 1124 < (1 + (8 / 3) * (2 / 3) ^ 1124) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3052) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3052) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3052 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1123) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1124) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1125) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1124) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1124 {s : ℕ} (hs : 3052 ≤ s) :
    epeakE s 1124 < (1 + (8 / 3) * (2 / 3) ^ 1124) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1124

theorem dc_neg_of_ge_m1124 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1124)) / 16 + G / (64 * 3 ^ 1124))
        + epeakE s 1124)
    (hs : 3052 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1124

theorem threshold_m1125 : epeakE 3055 1125 < (1 + (8 / 3) * (2 / 3) ^ 1125) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3055) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3055) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3055 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1124) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1125) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1126) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1125) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1125 {s : ℕ} (hs : 3055 ≤ s) :
    epeakE s 1125 < (1 + (8 / 3) * (2 / 3) ^ 1125) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1125

theorem dc_neg_of_ge_m1125 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1125)) / 16 + G / (64 * 3 ^ 1125))
        + epeakE s 1125)
    (hs : 3055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1125

theorem threshold_m1126 : epeakE 3058 1126 < (1 + (8 / 3) * (2 / 3) ^ 1126) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3058) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3058) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3058 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1125) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1126) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1127) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1126) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1126 {s : ℕ} (hs : 3058 ≤ s) :
    epeakE s 1126 < (1 + (8 / 3) * (2 / 3) ^ 1126) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1126

theorem dc_neg_of_ge_m1126 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1126)) / 16 + G / (64 * 3 ^ 1126))
        + epeakE s 1126)
    (hs : 3058 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1126

theorem threshold_m1127 : epeakE 3061 1127 < (1 + (8 / 3) * (2 / 3) ^ 1127) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3061) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3061) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3061 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1126) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1127) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1128) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1127) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1127 {s : ℕ} (hs : 3061 ≤ s) :
    epeakE s 1127 < (1 + (8 / 3) * (2 / 3) ^ 1127) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1127

theorem dc_neg_of_ge_m1127 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1127)) / 16 + G / (64 * 3 ^ 1127))
        + epeakE s 1127)
    (hs : 3061 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1127

end CollatzConjecture.EPeakDcThresholdsExt140
