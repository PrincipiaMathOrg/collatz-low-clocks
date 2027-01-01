import Collatz.Community.Ledger.EPeakDcThresholdsExt138

-- dc thresholds, importing landed Ext138. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt146

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1168 : epeakE 3172 1168 < (1 + (8 / 3) * (2 / 3) ^ 1168) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3172) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3172) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3172 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1167) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1168) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1169) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1168) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1168 {s : ℕ} (hs : 3172 ≤ s) :
    epeakE s 1168 < (1 + (8 / 3) * (2 / 3) ^ 1168) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1168
theorem dc_neg_of_ge_m1168 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1168)) / 16 + G / (64 * 3 ^ 1168)) + epeakE s 1168)
    (hs : 3172 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1168


theorem threshold_m1169 : epeakE 3174 1169 < (1 + (8 / 3) * (2 / 3) ^ 1169) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3174) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3174) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3174 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1168) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1169) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1170) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1169) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1169 {s : ℕ} (hs : 3174 ≤ s) :
    epeakE s 1169 < (1 + (8 / 3) * (2 / 3) ^ 1169) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1169
theorem dc_neg_of_ge_m1169 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1169)) / 16 + G / (64 * 3 ^ 1169)) + epeakE s 1169)
    (hs : 3174 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1169


theorem threshold_m1170 : epeakE 3177 1170 < (1 + (8 / 3) * (2 / 3) ^ 1170) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3177) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3177) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3177 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1169) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1170) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1171) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1170) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1170 {s : ℕ} (hs : 3177 ≤ s) :
    epeakE s 1170 < (1 + (8 / 3) * (2 / 3) ^ 1170) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1170
theorem dc_neg_of_ge_m1170 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1170)) / 16 + G / (64 * 3 ^ 1170)) + epeakE s 1170)
    (hs : 3177 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1170


theorem threshold_m1171 : epeakE 3180 1171 < (1 + (8 / 3) * (2 / 3) ^ 1171) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3180) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3180) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3180 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1170) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1171) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1172) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1171) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1171 {s : ℕ} (hs : 3180 ≤ s) :
    epeakE s 1171 < (1 + (8 / 3) * (2 / 3) ^ 1171) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1171
theorem dc_neg_of_ge_m1171 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1171)) / 16 + G / (64 * 3 ^ 1171)) + epeakE s 1171)
    (hs : 3180 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1171


theorem threshold_m1172 : epeakE 3182 1172 < (1 + (8 / 3) * (2 / 3) ^ 1172) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3182) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3182) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3182 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1171) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1172) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1173) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1172) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1172 {s : ℕ} (hs : 3182 ≤ s) :
    epeakE s 1172 < (1 + (8 / 3) * (2 / 3) ^ 1172) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1172
theorem dc_neg_of_ge_m1172 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1172)) / 16 + G / (64 * 3 ^ 1172)) + epeakE s 1172)
    (hs : 3182 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1172


theorem threshold_m1173 : epeakE 3185 1173 < (1 + (8 / 3) * (2 / 3) ^ 1173) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3185) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3185) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3185 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1172) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1173) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1174) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1173) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1173 {s : ℕ} (hs : 3185 ≤ s) :
    epeakE s 1173 < (1 + (8 / 3) * (2 / 3) ^ 1173) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1173
theorem dc_neg_of_ge_m1173 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1173)) / 16 + G / (64 * 3 ^ 1173)) + epeakE s 1173)
    (hs : 3185 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1173


theorem threshold_m1174 : epeakE 3188 1174 < (1 + (8 / 3) * (2 / 3) ^ 1174) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3188) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3188) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3188 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1173) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1174) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1175) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1174) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1174 {s : ℕ} (hs : 3188 ≤ s) :
    epeakE s 1174 < (1 + (8 / 3) * (2 / 3) ^ 1174) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1174
theorem dc_neg_of_ge_m1174 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1174)) / 16 + G / (64 * 3 ^ 1174)) + epeakE s 1174)
    (hs : 3188 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1174


theorem threshold_m1175 : epeakE 3191 1175 < (1 + (8 / 3) * (2 / 3) ^ 1175) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3191) = ((((108 / 125 : ℝ))) ^ 128) ^ 24 * (((108 / 125 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3191) = ((((2 / 3 : ℝ))) ^ 128) ^ 24 * (((2 / 3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3191 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1174) = ((((2 : ℝ))) ^ 128) ^ 9 * (((2 : ℝ))) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1175) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1176) = ((((3 : ℝ))) ^ 128) ^ 9 * (((3 : ℝ))) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1175) = ((((2 / 3 : ℝ))) ^ 128) ^ 9 * (((2 / 3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1175 {s : ℕ} (hs : 3191 ≤ s) :
    epeakE s 1175 < (1 + (8 / 3) * (2 / 3) ^ 1175) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1175
theorem dc_neg_of_ge_m1175 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1175)) / 16 + G / (64 * 3 ^ 1175)) + epeakE s 1175)
    (hs : 3191 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1175


end CollatzConjecture.EPeakDcThresholdsExt146
