import Collatz.Community.Ledger.EPeakDcThresholdsExt134

/- [lean-e] dc sign thresholds m=1128..1135 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt141

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1128 : epeakE 3063 1128 < (1 + (8 / 3) * (2 / 3) ^ 1128) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3063) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3063) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3063 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1127) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1128) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1129) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1128) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1128 {s : ℕ} (hs : 3063 ≤ s) :
    epeakE s 1128 < (1 + (8 / 3) * (2 / 3) ^ 1128) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1128

theorem dc_neg_of_ge_m1128 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1128)) / 16 + G / (64 * 3 ^ 1128))
        + epeakE s 1128)
    (hs : 3063 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1128

theorem threshold_m1129 : epeakE 3066 1129 < (1 + (8 / 3) * (2 / 3) ^ 1129) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3066) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3066) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3066 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1128) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1129) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1130) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1129) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1129 {s : ℕ} (hs : 3066 ≤ s) :
    epeakE s 1129 < (1 + (8 / 3) * (2 / 3) ^ 1129) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1129

theorem dc_neg_of_ge_m1129 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1129)) / 16 + G / (64 * 3 ^ 1129))
        + epeakE s 1129)
    (hs : 3066 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1129

theorem threshold_m1130 : epeakE 3069 1130 < (1 + (8 / 3) * (2 / 3) ^ 1130) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3069) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3069) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3069 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1129) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1130) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1131) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1130) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1130 {s : ℕ} (hs : 3069 ≤ s) :
    epeakE s 1130 < (1 + (8 / 3) * (2 / 3) ^ 1130) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1130

theorem dc_neg_of_ge_m1130 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1130)) / 16 + G / (64 * 3 ^ 1130))
        + epeakE s 1130)
    (hs : 3069 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1130

theorem threshold_m1131 : epeakE 3071 1131 < (1 + (8 / 3) * (2 / 3) ^ 1131) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3071) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3071) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3071 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1130) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1131) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1132) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1131) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1131 {s : ℕ} (hs : 3071 ≤ s) :
    epeakE s 1131 < (1 + (8 / 3) * (2 / 3) ^ 1131) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1131

theorem dc_neg_of_ge_m1131 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1131)) / 16 + G / (64 * 3 ^ 1131))
        + epeakE s 1131)
    (hs : 3071 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1131

theorem threshold_m1132 : epeakE 3074 1132 < (1 + (8 / 3) * (2 / 3) ^ 1132) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3074) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3074) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3074 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1131) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1132) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1133) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1132) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1132 {s : ℕ} (hs : 3074 ≤ s) :
    epeakE s 1132 < (1 + (8 / 3) * (2 / 3) ^ 1132) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1132

theorem dc_neg_of_ge_m1132 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1132)) / 16 + G / (64 * 3 ^ 1132))
        + epeakE s 1132)
    (hs : 3074 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1132

theorem threshold_m1133 : epeakE 3077 1133 < (1 + (8 / 3) * (2 / 3) ^ 1133) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3077) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3077) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3077 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1132) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1133) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1134) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1133) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1133 {s : ℕ} (hs : 3077 ≤ s) :
    epeakE s 1133 < (1 + (8 / 3) * (2 / 3) ^ 1133) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1133

theorem dc_neg_of_ge_m1133 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1133)) / 16 + G / (64 * 3 ^ 1133))
        + epeakE s 1133)
    (hs : 3077 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1133

theorem threshold_m1134 : epeakE 3079 1134 < (1 + (8 / 3) * (2 / 3) ^ 1134) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3079) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3079) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3079 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1133) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1134) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1135) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1134) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1134 {s : ℕ} (hs : 3079 ≤ s) :
    epeakE s 1134 < (1 + (8 / 3) * (2 / 3) ^ 1134) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1134

theorem dc_neg_of_ge_m1134 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1134)) / 16 + G / (64 * 3 ^ 1134))
        + epeakE s 1134)
    (hs : 3079 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1134

theorem threshold_m1135 : epeakE 3082 1135 < (1 + (8 / 3) * (2 / 3) ^ 1135) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3082) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3082) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3082 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1134) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1135) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1136) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1135) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1135 {s : ℕ} (hs : 3082 ≤ s) :
    epeakE s 1135 < (1 + (8 / 3) * (2 / 3) ^ 1135) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1135

theorem dc_neg_of_ge_m1135 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1135)) / 16 + G / (64 * 3 ^ 1135))
        + epeakE s 1135)
    (hs : 3082 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1135

end CollatzConjecture.EPeakDcThresholdsExt141
