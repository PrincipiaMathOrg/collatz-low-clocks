import Collatz.Community.Ledger.EPeakDcThresholdsExt132
/- [lean-e] dc sign thresholds m=1216..1223 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext132
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt152

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1216 : epeakE 3302 1216 < (1 + (8 / 3) * (2 / 3) ^ 1216) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3302) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3302) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3302 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1215) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1216) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1217) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1216) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1216 {s : ℕ} (hs : 3302 ≤ s) :
    epeakE s 1216 < (1 + (8 / 3) * (2 / 3) ^ 1216) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1216

theorem dc_neg_of_ge_m1216 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1216)) / 16 + G / (64 * 3 ^ 1216))
        + epeakE s 1216)
    (hs : 3302 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1216

theorem threshold_m1217 : epeakE 3304 1217 < (1 + (8 / 3) * (2 / 3) ^ 1217) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3304) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3304) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3304 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1216) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1217) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1218) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1217) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1217 {s : ℕ} (hs : 3304 ≤ s) :
    epeakE s 1217 < (1 + (8 / 3) * (2 / 3) ^ 1217) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1217

theorem dc_neg_of_ge_m1217 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1217)) / 16 + G / (64 * 3 ^ 1217))
        + epeakE s 1217)
    (hs : 3304 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1217

theorem threshold_m1218 : epeakE 3307 1218 < (1 + (8 / 3) * (2 / 3) ^ 1218) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3307) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3307) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3307 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1217) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1218) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1219) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1218) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1218 {s : ℕ} (hs : 3307 ≤ s) :
    epeakE s 1218 < (1 + (8 / 3) * (2 / 3) ^ 1218) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1218

theorem dc_neg_of_ge_m1218 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1218)) / 16 + G / (64 * 3 ^ 1218))
        + epeakE s 1218)
    (hs : 3307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1218

theorem threshold_m1219 : epeakE 3310 1219 < (1 + (8 / 3) * (2 / 3) ^ 1219) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3310) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3310) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3310 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1218) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1219) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1220) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1219) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1219 {s : ℕ} (hs : 3310 ≤ s) :
    epeakE s 1219 < (1 + (8 / 3) * (2 / 3) ^ 1219) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1219

theorem dc_neg_of_ge_m1219 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1219)) / 16 + G / (64 * 3 ^ 1219))
        + epeakE s 1219)
    (hs : 3310 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1219

theorem threshold_m1220 : epeakE 3312 1220 < (1 + (8 / 3) * (2 / 3) ^ 1220) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3312) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3312) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3312 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1219) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1220) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1221) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1220) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1220 {s : ℕ} (hs : 3312 ≤ s) :
    epeakE s 1220 < (1 + (8 / 3) * (2 / 3) ^ 1220) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1220

theorem dc_neg_of_ge_m1220 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1220)) / 16 + G / (64 * 3 ^ 1220))
        + epeakE s 1220)
    (hs : 3312 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1220

theorem threshold_m1221 : epeakE 3315 1221 < (1 + (8 / 3) * (2 / 3) ^ 1221) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3315) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3315) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3315 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1220) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1221) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1222) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1221) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1221 {s : ℕ} (hs : 3315 ≤ s) :
    epeakE s 1221 < (1 + (8 / 3) * (2 / 3) ^ 1221) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1221

theorem dc_neg_of_ge_m1221 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1221)) / 16 + G / (64 * 3 ^ 1221))
        + epeakE s 1221)
    (hs : 3315 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1221

theorem threshold_m1222 : epeakE 3318 1222 < (1 + (8 / 3) * (2 / 3) ^ 1222) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3318) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3318) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3318 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1221) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1222) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1223) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1222) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1222 {s : ℕ} (hs : 3318 ≤ s) :
    epeakE s 1222 < (1 + (8 / 3) * (2 / 3) ^ 1222) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1222

theorem dc_neg_of_ge_m1222 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1222)) / 16 + G / (64 * 3 ^ 1222))
        + epeakE s 1222)
    (hs : 3318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1222

theorem threshold_m1223 : epeakE 3321 1223 < (1 + (8 / 3) * (2 / 3) ^ 1223) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3321) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3321) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3321 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1222) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1223) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1224) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1223) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1223 {s : ℕ} (hs : 3321 ≤ s) :
    epeakE s 1223 < (1 + (8 / 3) * (2 / 3) ^ 1223) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1223

theorem dc_neg_of_ge_m1223 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1223)) / 16 + G / (64 * 3 ^ 1223))
        + epeakE s 1223)
    (hs : 3321 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1223

end CollatzConjecture.EPeakDcThresholdsExt152
