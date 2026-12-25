import Collatz.Community.Ledger.EPeakDcThresholdsExt144

/- [lean-e] dc sign thresholds m=1208..1215 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt144; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt151

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1208 : epeakE 3280 1208 < (1 + (8 / 3) * (2 / 3) ^ 1208) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3280) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3280) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3280 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1207) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1208) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1209) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1208) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1208 {s : ℕ} (hs : 3280 ≤ s) :
    epeakE s 1208 < (1 + (8 / 3) * (2 / 3) ^ 1208) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1208

theorem dc_neg_of_ge_m1208 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1208)) / 16 + G / (64 * 3 ^ 1208))
        + epeakE s 1208)
    (hs : 3280 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1208

theorem threshold_m1209 : epeakE 3283 1209 < (1 + (8 / 3) * (2 / 3) ^ 1209) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3283) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3283) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3283 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1208) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1209) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1210) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1209) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1209 {s : ℕ} (hs : 3283 ≤ s) :
    epeakE s 1209 < (1 + (8 / 3) * (2 / 3) ^ 1209) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1209

theorem dc_neg_of_ge_m1209 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1209)) / 16 + G / (64 * 3 ^ 1209))
        + epeakE s 1209)
    (hs : 3283 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1209

theorem threshold_m1210 : epeakE 3285 1210 < (1 + (8 / 3) * (2 / 3) ^ 1210) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3285) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3285) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3285 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1209) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1210) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1211) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1210) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1210 {s : ℕ} (hs : 3285 ≤ s) :
    epeakE s 1210 < (1 + (8 / 3) * (2 / 3) ^ 1210) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1210

theorem dc_neg_of_ge_m1210 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1210)) / 16 + G / (64 * 3 ^ 1210))
        + epeakE s 1210)
    (hs : 3285 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1210

theorem threshold_m1211 : epeakE 3288 1211 < (1 + (8 / 3) * (2 / 3) ^ 1211) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3288) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3288) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3288 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1210) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1211) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1212) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1211) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1211 {s : ℕ} (hs : 3288 ≤ s) :
    epeakE s 1211 < (1 + (8 / 3) * (2 / 3) ^ 1211) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1211

theorem dc_neg_of_ge_m1211 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1211)) / 16 + G / (64 * 3 ^ 1211))
        + epeakE s 1211)
    (hs : 3288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1211

theorem threshold_m1212 : epeakE 3291 1212 < (1 + (8 / 3) * (2 / 3) ^ 1212) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3291) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3291) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3291 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1211) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1212) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1213) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1212) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1212 {s : ℕ} (hs : 3291 ≤ s) :
    epeakE s 1212 < (1 + (8 / 3) * (2 / 3) ^ 1212) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1212

theorem dc_neg_of_ge_m1212 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1212)) / 16 + G / (64 * 3 ^ 1212))
        + epeakE s 1212)
    (hs : 3291 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1212

theorem threshold_m1213 : epeakE 3294 1213 < (1 + (8 / 3) * (2 / 3) ^ 1213) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3294) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3294) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3294 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1212) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1213) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1214) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1213) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1213 {s : ℕ} (hs : 3294 ≤ s) :
    epeakE s 1213 < (1 + (8 / 3) * (2 / 3) ^ 1213) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1213

theorem dc_neg_of_ge_m1213 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1213)) / 16 + G / (64 * 3 ^ 1213))
        + epeakE s 1213)
    (hs : 3294 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1213

theorem threshold_m1214 : epeakE 3296 1214 < (1 + (8 / 3) * (2 / 3) ^ 1214) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3296) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3296) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3296 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1213) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1214) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1215) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1214) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1214 {s : ℕ} (hs : 3296 ≤ s) :
    epeakE s 1214 < (1 + (8 / 3) * (2 / 3) ^ 1214) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1214

theorem dc_neg_of_ge_m1214 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1214)) / 16 + G / (64 * 3 ^ 1214))
        + epeakE s 1214)
    (hs : 3296 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1214

theorem threshold_m1215 : epeakE 3299 1215 < (1 + (8 / 3) * (2 / 3) ^ 1215) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3299) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3299) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3299 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1214) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1215) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1216) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1215) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1215 {s : ℕ} (hs : 3299 ≤ s) :
    epeakE s 1215 < (1 + (8 / 3) * (2 / 3) ^ 1215) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1215

theorem dc_neg_of_ge_m1215 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1215)) / 16 + G / (64 * 3 ^ 1215))
        + epeakE s 1215)
    (hs : 3299 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1215

end CollatzConjecture.EPeakDcThresholdsExt151
