import Collatz.Community.Ledger.EPeakDcThresholdsExt139

-- [lean-e] dc sign thresholds m=1200..1207 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt139; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt150

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1200 : epeakE 3258 1200 < (1 + (8 / 3) * (2 / 3) ^ 1200) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3258) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3258) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3260) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1199) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1200) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1201) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1200) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1200 {s : ℕ} (hs : 3258 ≤ s) :
    epeakE s 1200 < (1 + (8 / 3) * (2 / 3) ^ 1200) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1200

theorem dc_neg_of_ge_m1200 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1200)) / 16 + G / (64 * 3 ^ 1200))
        + epeakE s 1200)
    (hs : 3258 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1200

theorem threshold_m1201 : epeakE 3261 1201 < (1 + (8 / 3) * (2 / 3) ^ 1201) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3261) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3261) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3263) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1200) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1201) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1202) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1201) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1201 {s : ℕ} (hs : 3261 ≤ s) :
    epeakE s 1201 < (1 + (8 / 3) * (2 / 3) ^ 1201) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1201

theorem dc_neg_of_ge_m1201 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1201)) / 16 + G / (64 * 3 ^ 1201))
        + epeakE s 1201)
    (hs : 3261 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1201

theorem threshold_m1202 : epeakE 3264 1202 < (1 + (8 / 3) * (2 / 3) ^ 1202) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3264) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3264) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3266) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1201) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1202) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1203) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1202) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1202 {s : ℕ} (hs : 3264 ≤ s) :
    epeakE s 1202 < (1 + (8 / 3) * (2 / 3) ^ 1202) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1202

theorem dc_neg_of_ge_m1202 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1202)) / 16 + G / (64 * 3 ^ 1202))
        + epeakE s 1202)
    (hs : 3264 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1202

theorem threshold_m1203 : epeakE 3266 1203 < (1 + (8 / 3) * (2 / 3) ^ 1203) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3266) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3266) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3268) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1202) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1203) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1204) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1203) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1203 {s : ℕ} (hs : 3266 ≤ s) :
    epeakE s 1203 < (1 + (8 / 3) * (2 / 3) ^ 1203) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1203

theorem dc_neg_of_ge_m1203 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1203)) / 16 + G / (64 * 3 ^ 1203))
        + epeakE s 1203)
    (hs : 3266 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1203

theorem threshold_m1204 : epeakE 3269 1204 < (1 + (8 / 3) * (2 / 3) ^ 1204) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3269) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3269) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3271) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1203) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1204) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1205) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1204) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1204 {s : ℕ} (hs : 3269 ≤ s) :
    epeakE s 1204 < (1 + (8 / 3) * (2 / 3) ^ 1204) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1204

theorem dc_neg_of_ge_m1204 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1204)) / 16 + G / (64 * 3 ^ 1204))
        + epeakE s 1204)
    (hs : 3269 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1204

theorem threshold_m1205 : epeakE 3272 1205 < (1 + (8 / 3) * (2 / 3) ^ 1205) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3272) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3272) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3274) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1204) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1205) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1206) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1205) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1205 {s : ℕ} (hs : 3272 ≤ s) :
    epeakE s 1205 < (1 + (8 / 3) * (2 / 3) ^ 1205) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1205

theorem dc_neg_of_ge_m1205 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1205)) / 16 + G / (64 * 3 ^ 1205))
        + epeakE s 1205)
    (hs : 3272 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1205

theorem threshold_m1206 : epeakE 3275 1206 < (1 + (8 / 3) * (2 / 3) ^ 1206) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3275) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3275) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3277) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1205) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1206) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1207) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1206) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1206 {s : ℕ} (hs : 3275 ≤ s) :
    epeakE s 1206 < (1 + (8 / 3) * (2 / 3) ^ 1206) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1206

theorem dc_neg_of_ge_m1206 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1206)) / 16 + G / (64 * 3 ^ 1206))
        + epeakE s 1206)
    (hs : 3275 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1206

theorem threshold_m1207 : epeakE 3277 1207 < (1 + (8 / 3) * (2 / 3) ^ 1207) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3277) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3277) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3279) = (((2 : ℝ)) ^ 128) ^ 25 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1206) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1207) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1208) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1207) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1207 {s : ℕ} (hs : 3277 ≤ s) :
    epeakE s 1207 < (1 + (8 / 3) * (2 / 3) ^ 1207) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1207

theorem dc_neg_of_ge_m1207 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1207)) / 16 + G / (64 * 3 ^ 1207))
        + epeakE s 1207)
    (hs : 3277 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1207

end CollatzConjecture.EPeakDcThresholdsExt150
