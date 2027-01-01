import Collatz.Community.Ledger.EPeakDcThresholdsExt272

-- [lean-e] dc sign thresholds m=2288..2295 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt272; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt286

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2288 : epeakE 6206 2288 < (1 + (8 / 3) * (2 / 3) ^ 2288) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6206) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6206) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6206 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2287) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2288) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2289) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2288) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2288 {s : ℕ} (hs : 6206 ≤ s) :
    epeakE s 2288 < (1 + (8 / 3) * (2 / 3) ^ 2288) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2288

theorem dc_neg_of_ge_m2288 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2288)) / 16 + G / (64 * 3 ^ 2288))
        + epeakE s 2288)
    (hs : 6206 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2288


theorem threshold_m2289 : epeakE 6209 2289 < (1 + (8 / 3) * (2 / 3) ^ 2289) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6209) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6209) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6209 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2288) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2289) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2290) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2289) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2289 {s : ℕ} (hs : 6209 ≤ s) :
    epeakE s 2289 < (1 + (8 / 3) * (2 / 3) ^ 2289) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2289

theorem dc_neg_of_ge_m2289 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2289)) / 16 + G / (64 * 3 ^ 2289))
        + epeakE s 2289)
    (hs : 6209 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2289


theorem threshold_m2290 : epeakE 6212 2290 < (1 + (8 / 3) * (2 / 3) ^ 2290) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6212) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6212) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6212 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2289) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2290) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2291) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2290) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2290 {s : ℕ} (hs : 6212 ≤ s) :
    epeakE s 2290 < (1 + (8 / 3) * (2 / 3) ^ 2290) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2290

theorem dc_neg_of_ge_m2290 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2290)) / 16 + G / (64 * 3 ^ 2290))
        + epeakE s 2290)
    (hs : 6212 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2290


theorem threshold_m2291 : epeakE 6214 2291 < (1 + (8 / 3) * (2 / 3) ^ 2291) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6214) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6214) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6214 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2290) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2291) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2292) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2291) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2291 {s : ℕ} (hs : 6214 ≤ s) :
    epeakE s 2291 < (1 + (8 / 3) * (2 / 3) ^ 2291) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2291

theorem dc_neg_of_ge_m2291 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2291)) / 16 + G / (64 * 3 ^ 2291))
        + epeakE s 2291)
    (hs : 6214 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2291


theorem threshold_m2292 : epeakE 6217 2292 < (1 + (8 / 3) * (2 / 3) ^ 2292) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6217) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6217) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6217 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2291) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2292) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2293) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2292) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2292 {s : ℕ} (hs : 6217 ≤ s) :
    epeakE s 2292 < (1 + (8 / 3) * (2 / 3) ^ 2292) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2292

theorem dc_neg_of_ge_m2292 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2292)) / 16 + G / (64 * 3 ^ 2292))
        + epeakE s 2292)
    (hs : 6217 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2292


theorem threshold_m2293 : epeakE 6220 2293 < (1 + (8 / 3) * (2 / 3) ^ 2293) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6220) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6220) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6220 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2292) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2293) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2294) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2293) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2293 {s : ℕ} (hs : 6220 ≤ s) :
    epeakE s 2293 < (1 + (8 / 3) * (2 / 3) ^ 2293) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2293

theorem dc_neg_of_ge_m2293 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2293)) / 16 + G / (64 * 3 ^ 2293))
        + epeakE s 2293)
    (hs : 6220 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2293


theorem threshold_m2294 : epeakE 6223 2294 < (1 + (8 / 3) * (2 / 3) ^ 2294) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6223) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6223) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6223 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2293) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2294) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2295) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2294) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2294 {s : ℕ} (hs : 6223 ≤ s) :
    epeakE s 2294 < (1 + (8 / 3) * (2 / 3) ^ 2294) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2294

theorem dc_neg_of_ge_m2294 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2294)) / 16 + G / (64 * 3 ^ 2294))
        + epeakE s 2294)
    (hs : 6223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2294


theorem threshold_m2295 : epeakE 6225 2295 < (1 + (8 / 3) * (2 / 3) ^ 2295) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6225) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6225) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6225 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2294) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2295) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2296) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2295) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2295 {s : ℕ} (hs : 6225 ≤ s) :
    epeakE s 2295 < (1 + (8 / 3) * (2 / 3) ^ 2295) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2295

theorem dc_neg_of_ge_m2295 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2295)) / 16 + G / (64 * 3 ^ 2295))
        + epeakE s 2295)
    (hs : 6225 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2295


end CollatzConjecture.EPeakDcThresholdsExt286
