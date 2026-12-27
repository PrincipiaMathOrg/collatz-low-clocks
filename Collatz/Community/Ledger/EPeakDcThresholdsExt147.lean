import Collatz.Community.Ledger.EPeakDcThresholdsExt142

/- [lean-e] dc sign thresholds m=1176..1183 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext143-146 held unlanded at claim time, imports landed Ext142 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt147

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1176 : epeakE 3193 1176 < (1 + (8 / 3) * (2 / 3) ^ 1176) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3193) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3193) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3193 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1175) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1176) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1177) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1176) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1176 {s : ℕ} (hs : 3193 ≤ s) :
    epeakE s 1176 < (1 + (8 / 3) * (2 / 3) ^ 1176) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1176

theorem dc_neg_of_ge_m1176 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1176)) / 16 + G / (64 * 3 ^ 1176))
        + epeakE s 1176)
    (hs : 3193 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1176

theorem threshold_m1177 : epeakE 3196 1177 < (1 + (8 / 3) * (2 / 3) ^ 1177) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3196) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3196) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3196 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1176) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1177) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1178) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1177) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1177 {s : ℕ} (hs : 3196 ≤ s) :
    epeakE s 1177 < (1 + (8 / 3) * (2 / 3) ^ 1177) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1177

theorem dc_neg_of_ge_m1177 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1177)) / 16 + G / (64 * 3 ^ 1177))
        + epeakE s 1177)
    (hs : 3196 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1177

theorem threshold_m1178 : epeakE 3199 1178 < (1 + (8 / 3) * (2 / 3) ^ 1178) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3199) = ((108 / 125 : ℝ) ^ 128) ^ 24 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3199) = ((2 / 3 : ℝ) ^ 128) ^ 24 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3199 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 129 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1177) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1178) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1179) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1178) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1178 {s : ℕ} (hs : 3199 ≤ s) :
    epeakE s 1178 < (1 + (8 / 3) * (2 / 3) ^ 1178) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1178

theorem dc_neg_of_ge_m1178 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1178)) / 16 + G / (64 * 3 ^ 1178))
        + epeakE s 1178)
    (hs : 3199 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1178

theorem threshold_m1179 : epeakE 3201 1179 < (1 + (8 / 3) * (2 / 3) ^ 1179) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3201) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3201) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3201 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1178) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1179) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1180) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1179) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1179 {s : ℕ} (hs : 3201 ≤ s) :
    epeakE s 1179 < (1 + (8 / 3) * (2 / 3) ^ 1179) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1179

theorem dc_neg_of_ge_m1179 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1179)) / 16 + G / (64 * 3 ^ 1179))
        + epeakE s 1179)
    (hs : 3201 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1179

theorem threshold_m1180 : epeakE 3204 1180 < (1 + (8 / 3) * (2 / 3) ^ 1180) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3204) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3204) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3204 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1179) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1180) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1181) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1180) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1180 {s : ℕ} (hs : 3204 ≤ s) :
    epeakE s 1180 < (1 + (8 / 3) * (2 / 3) ^ 1180) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1180

theorem dc_neg_of_ge_m1180 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1180)) / 16 + G / (64 * 3 ^ 1180))
        + epeakE s 1180)
    (hs : 3204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1180

theorem threshold_m1181 : epeakE 3207 1181 < (1 + (8 / 3) * (2 / 3) ^ 1181) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3207) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3207) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3207 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1180) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1181) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1182) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1181) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1181 {s : ℕ} (hs : 3207 ≤ s) :
    epeakE s 1181 < (1 + (8 / 3) * (2 / 3) ^ 1181) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1181

theorem dc_neg_of_ge_m1181 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1181)) / 16 + G / (64 * 3 ^ 1181))
        + epeakE s 1181)
    (hs : 3207 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1181

theorem threshold_m1182 : epeakE 3210 1182 < (1 + (8 / 3) * (2 / 3) ^ 1182) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3210) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3210) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3210 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1181) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1182) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1183) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1182) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1182 {s : ℕ} (hs : 3210 ≤ s) :
    epeakE s 1182 < (1 + (8 / 3) * (2 / 3) ^ 1182) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1182

theorem dc_neg_of_ge_m1182 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1182)) / 16 + G / (64 * 3 ^ 1182))
        + epeakE s 1182)
    (hs : 3210 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1182

theorem threshold_m1183 : epeakE 3212 1183 < (1 + (8 / 3) * (2 / 3) ^ 1183) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3212) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3212) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3212 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1182) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1183) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1184) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1183) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1183 {s : ℕ} (hs : 3212 ≤ s) :
    epeakE s 1183 < (1 + (8 / 3) * (2 / 3) ^ 1183) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1183

theorem dc_neg_of_ge_m1183 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1183)) / 16 + G / (64 * 3 ^ 1183))
        + epeakE s 1183)
    (hs : 3212 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1183

end CollatzConjecture.EPeakDcThresholdsExt147
