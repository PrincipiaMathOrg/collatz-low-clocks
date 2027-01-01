import Collatz.Community.Ledger.EPeakDcThresholdsExt135

/- [lean-e] dc sign thresholds m=1136..1143 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext136-141 held unlanded at claim time, imports landed Ext135 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt142

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1136 : epeakE 3085 1136 < (1 + (8 / 3) * (2 / 3) ^ 1136) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3085) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3085) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3085 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1135) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1136) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1137) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1136) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1136 {s : ℕ} (hs : 3085 ≤ s) :
    epeakE s 1136 < (1 + (8 / 3) * (2 / 3) ^ 1136) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1136

theorem dc_neg_of_ge_m1136 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1136)) / 16 + G / (64 * 3 ^ 1136))
        + epeakE s 1136)
    (hs : 3085 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1136

theorem threshold_m1137 : epeakE 3088 1137 < (1 + (8 / 3) * (2 / 3) ^ 1137) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3088) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3088) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3088 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1136) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1137) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1138) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1137) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1137 {s : ℕ} (hs : 3088 ≤ s) :
    epeakE s 1137 < (1 + (8 / 3) * (2 / 3) ^ 1137) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1137

theorem dc_neg_of_ge_m1137 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1137)) / 16 + G / (64 * 3 ^ 1137))
        + epeakE s 1137)
    (hs : 3088 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1137

theorem threshold_m1138 : epeakE 3090 1138 < (1 + (8 / 3) * (2 / 3) ^ 1138) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3090) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3090) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3090 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1137) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1138) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1139) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1138) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1138 {s : ℕ} (hs : 3090 ≤ s) :
    epeakE s 1138 < (1 + (8 / 3) * (2 / 3) ^ 1138) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1138

theorem dc_neg_of_ge_m1138 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1138)) / 16 + G / (64 * 3 ^ 1138))
        + epeakE s 1138)
    (hs : 3090 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1138

theorem threshold_m1139 : epeakE 3093 1139 < (1 + (8 / 3) * (2 / 3) ^ 1139) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3093) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3093) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3093 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1138) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1139) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1140) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1139) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1139 {s : ℕ} (hs : 3093 ≤ s) :
    epeakE s 1139 < (1 + (8 / 3) * (2 / 3) ^ 1139) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1139

theorem dc_neg_of_ge_m1139 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1139)) / 16 + G / (64 * 3 ^ 1139))
        + epeakE s 1139)
    (hs : 3093 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1139

theorem threshold_m1140 : epeakE 3096 1140 < (1 + (8 / 3) * (2 / 3) ^ 1140) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3096) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3096) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3096 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1139) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1140) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1141) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1140) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1140 {s : ℕ} (hs : 3096 ≤ s) :
    epeakE s 1140 < (1 + (8 / 3) * (2 / 3) ^ 1140) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1140

theorem dc_neg_of_ge_m1140 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1140)) / 16 + G / (64 * 3 ^ 1140))
        + epeakE s 1140)
    (hs : 3096 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1140

theorem threshold_m1141 : epeakE 3098 1141 < (1 + (8 / 3) * (2 / 3) ^ 1141) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3098) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3098) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3098 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1140) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1141) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1142) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1141) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1141 {s : ℕ} (hs : 3098 ≤ s) :
    epeakE s 1141 < (1 + (8 / 3) * (2 / 3) ^ 1141) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1141

theorem dc_neg_of_ge_m1141 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1141)) / 16 + G / (64 * 3 ^ 1141))
        + epeakE s 1141)
    (hs : 3098 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1141

theorem threshold_m1142 : epeakE 3101 1142 < (1 + (8 / 3) * (2 / 3) ^ 1142) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3101) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3101) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3101 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1141) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1142) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1143) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1142) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1142 {s : ℕ} (hs : 3101 ≤ s) :
    epeakE s 1142 < (1 + (8 / 3) * (2 / 3) ^ 1142) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1142

theorem dc_neg_of_ge_m1142 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1142)) / 16 + G / (64 * 3 ^ 1142))
        + epeakE s 1142)
    (hs : 3101 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1142

theorem threshold_m1143 : epeakE 3104 1143 < (1 + (8 / 3) * (2 / 3) ^ 1143) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3104) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3104) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3104 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1142) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1143) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1144) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1143) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1143 {s : ℕ} (hs : 3104 ≤ s) :
    epeakE s 1143 < (1 + (8 / 3) * (2 / 3) ^ 1143) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1143

theorem dc_neg_of_ge_m1143 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1143)) / 16 + G / (64 * 3 ^ 1143))
        + epeakE s 1143)
    (hs : 3104 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1143

end CollatzConjecture.EPeakDcThresholdsExt142
