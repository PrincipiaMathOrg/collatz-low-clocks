import Collatz.Community.Ledger.EPeakDcThresholdsExt136

/- [lean-e] dc sign thresholds m=1144..1151 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt136; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt143

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1144 : epeakE 3107 1144 < (1 + (8 / 3) * (2 / 3) ^ 1144) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3107) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3107) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3107 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1143) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1144) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1145) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1144) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1144 {s : ℕ} (hs : 3107 ≤ s) :
    epeakE s 1144 < (1 + (8 / 3) * (2 / 3) ^ 1144) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1144

theorem dc_neg_of_ge_m1144 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1144)) / 16 + G / (64 * 3 ^ 1144))
        + epeakE s 1144)
    (hs : 3107 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1144

theorem threshold_m1145 : epeakE 3109 1145 < (1 + (8 / 3) * (2 / 3) ^ 1145) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3109) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3109) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3109 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1144) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1145) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1146) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1145) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1145 {s : ℕ} (hs : 3109 ≤ s) :
    epeakE s 1145 < (1 + (8 / 3) * (2 / 3) ^ 1145) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1145

theorem dc_neg_of_ge_m1145 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1145)) / 16 + G / (64 * 3 ^ 1145))
        + epeakE s 1145)
    (hs : 3109 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1145

theorem threshold_m1146 : epeakE 3112 1146 < (1 + (8 / 3) * (2 / 3) ^ 1146) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3112) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3112) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3112 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1145) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1146) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1147) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1146) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1146 {s : ℕ} (hs : 3112 ≤ s) :
    epeakE s 1146 < (1 + (8 / 3) * (2 / 3) ^ 1146) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1146

theorem dc_neg_of_ge_m1146 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1146)) / 16 + G / (64 * 3 ^ 1146))
        + epeakE s 1146)
    (hs : 3112 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1146

theorem threshold_m1147 : epeakE 3115 1147 < (1 + (8 / 3) * (2 / 3) ^ 1147) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3115) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3115) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3115 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1146) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1147) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1148) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1147) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1147 {s : ℕ} (hs : 3115 ≤ s) :
    epeakE s 1147 < (1 + (8 / 3) * (2 / 3) ^ 1147) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1147

theorem dc_neg_of_ge_m1147 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1147)) / 16 + G / (64 * 3 ^ 1147))
        + epeakE s 1147)
    (hs : 3115 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1147

theorem threshold_m1148 : epeakE 3117 1148 < (1 + (8 / 3) * (2 / 3) ^ 1148) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3117) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3117) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3117 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1147) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1148) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1149) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1148) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1148 {s : ℕ} (hs : 3117 ≤ s) :
    epeakE s 1148 < (1 + (8 / 3) * (2 / 3) ^ 1148) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1148

theorem dc_neg_of_ge_m1148 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1148)) / 16 + G / (64 * 3 ^ 1148))
        + epeakE s 1148)
    (hs : 3117 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1148

theorem threshold_m1149 : epeakE 3120 1149 < (1 + (8 / 3) * (2 / 3) ^ 1149) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3120) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3120) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3120 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1148) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1149) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1150) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1149) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1149 {s : ℕ} (hs : 3120 ≤ s) :
    epeakE s 1149 < (1 + (8 / 3) * (2 / 3) ^ 1149) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1149

theorem dc_neg_of_ge_m1149 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1149)) / 16 + G / (64 * 3 ^ 1149))
        + epeakE s 1149)
    (hs : 3120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1149

theorem threshold_m1150 : epeakE 3123 1150 < (1 + (8 / 3) * (2 / 3) ^ 1150) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3123) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3123) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3123 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1149) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1150) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1151) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1150) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1150 {s : ℕ} (hs : 3123 ≤ s) :
    epeakE s 1150 < (1 + (8 / 3) * (2 / 3) ^ 1150) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1150

theorem dc_neg_of_ge_m1150 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1150)) / 16 + G / (64 * 3 ^ 1150))
        + epeakE s 1150)
    (hs : 3123 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1150

theorem threshold_m1151 : epeakE 3126 1151 < (1 + (8 / 3) * (2 / 3) ^ 1151) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3126) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3126) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3126 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1150) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1151) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1152) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1151) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1151 {s : ℕ} (hs : 3126 ≤ s) :
    epeakE s 1151 < (1 + (8 / 3) * (2 / 3) ^ 1151) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1151

theorem dc_neg_of_ge_m1151 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1151)) / 16 + G / (64 * 3 ^ 1151))
        + epeakE s 1151)
    (hs : 3126 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1151

end CollatzConjecture.EPeakDcThresholdsExt143
