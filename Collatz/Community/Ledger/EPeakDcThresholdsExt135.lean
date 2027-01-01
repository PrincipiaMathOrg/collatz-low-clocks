import Collatz.Community.Ledger.EPeakDcThresholdsExt131

/- [lean-e] dc sign thresholds m=1080..1087 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext132-134 held by tcejvan19 unlanded at claim time, imports landed Ext131 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt135

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1080 : epeakE 2933 1080 < (1 + (8 / 3) * (2 / 3) ^ 1080) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2933) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2933) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2933 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1079) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1080) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1081) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1080) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1080 {s : ℕ} (hs : 2933 ≤ s) :
    epeakE s 1080 < (1 + (8 / 3) * (2 / 3) ^ 1080) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1080

theorem dc_neg_of_ge_m1080 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1080)) / 16 + G / (64 * 3 ^ 1080))
        + epeakE s 1080)
    (hs : 2933 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1080

theorem threshold_m1081 : epeakE 2936 1081 < (1 + (8 / 3) * (2 / 3) ^ 1081) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2936) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2936) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2936 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1080) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1081) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1082) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1081) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1081 {s : ℕ} (hs : 2936 ≤ s) :
    epeakE s 1081 < (1 + (8 / 3) * (2 / 3) ^ 1081) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1081

theorem dc_neg_of_ge_m1081 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1081)) / 16 + G / (64 * 3 ^ 1081))
        + epeakE s 1081)
    (hs : 2936 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1081

theorem threshold_m1082 : epeakE 2939 1082 < (1 + (8 / 3) * (2 / 3) ^ 1082) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2939) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2939) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2939 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1081) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1082) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1083) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1082) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1082 {s : ℕ} (hs : 2939 ≤ s) :
    epeakE s 1082 < (1 + (8 / 3) * (2 / 3) ^ 1082) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1082

theorem dc_neg_of_ge_m1082 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1082)) / 16 + G / (64 * 3 ^ 1082))
        + epeakE s 1082)
    (hs : 2939 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1082

theorem threshold_m1083 : epeakE 2941 1083 < (1 + (8 / 3) * (2 / 3) ^ 1083) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2941) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2941) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2941 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1082) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1083) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1084) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1083) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1083 {s : ℕ} (hs : 2941 ≤ s) :
    epeakE s 1083 < (1 + (8 / 3) * (2 / 3) ^ 1083) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1083

theorem dc_neg_of_ge_m1083 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1083)) / 16 + G / (64 * 3 ^ 1083))
        + epeakE s 1083)
    (hs : 2941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1083

theorem threshold_m1084 : epeakE 2944 1084 < (1 + (8 / 3) * (2 / 3) ^ 1084) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2944) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2944) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2944 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1083) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1084) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1085) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1084) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1084 {s : ℕ} (hs : 2944 ≤ s) :
    epeakE s 1084 < (1 + (8 / 3) * (2 / 3) ^ 1084) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1084

theorem dc_neg_of_ge_m1084 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1084)) / 16 + G / (64 * 3 ^ 1084))
        + epeakE s 1084)
    (hs : 2944 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1084

theorem threshold_m1085 : epeakE 2947 1085 < (1 + (8 / 3) * (2 / 3) ^ 1085) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2947) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2947) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2947 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1084) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1085) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1086) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1085) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1085 {s : ℕ} (hs : 2947 ≤ s) :
    epeakE s 1085 < (1 + (8 / 3) * (2 / 3) ^ 1085) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1085

theorem dc_neg_of_ge_m1085 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1085)) / 16 + G / (64 * 3 ^ 1085))
        + epeakE s 1085)
    (hs : 2947 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1085

theorem threshold_m1086 : epeakE 2949 1086 < (1 + (8 / 3) * (2 / 3) ^ 1086) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2949) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2949) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2949 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1085) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1086) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1087) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1086) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1086 {s : ℕ} (hs : 2949 ≤ s) :
    epeakE s 1086 < (1 + (8 / 3) * (2 / 3) ^ 1086) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1086

theorem dc_neg_of_ge_m1086 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1086)) / 16 + G / (64 * 3 ^ 1086))
        + epeakE s 1086)
    (hs : 2949 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1086

theorem threshold_m1087 : epeakE 2952 1087 < (1 + (8 / 3) * (2 / 3) ^ 1087) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2952) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2952) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2952 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1086) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1087) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1088) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1087) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1087 {s : ℕ} (hs : 2952 ≤ s) :
    epeakE s 1087 < (1 + (8 / 3) * (2 / 3) ^ 1087) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1087

theorem dc_neg_of_ge_m1087 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1087)) / 16 + G / (64 * 3 ^ 1087))
        + epeakE s 1087)
    (hs : 2952 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1087

end CollatzConjecture.EPeakDcThresholdsExt135
