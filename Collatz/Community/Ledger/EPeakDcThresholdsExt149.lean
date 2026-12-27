import Collatz.Community.Ledger.EPeakDcThresholdsExt144

-- [lean-e] dc sign thresholds m=1192..1199 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt144; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt149

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1192 : epeakE 3237 1192 < (1 + (8 / 3) * (2 / 3) ^ 1192) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3237) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3237) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3237 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1191) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1192) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1193) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1192) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1192 {s : ℕ} (hs : 3237 ≤ s) :
    epeakE s 1192 < (1 + (8 / 3) * (2 / 3) ^ 1192) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1192

theorem dc_neg_of_ge_m1192 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1192)) / 16 + G / (64 * 3 ^ 1192))
        + epeakE s 1192)
    (hs : 3237 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1192


theorem threshold_m1193 : epeakE 3239 1193 < (1 + (8 / 3) * (2 / 3) ^ 1193) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3239) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3239) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3239 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1192) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1193) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1194) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1193) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1193 {s : ℕ} (hs : 3239 ≤ s) :
    epeakE s 1193 < (1 + (8 / 3) * (2 / 3) ^ 1193) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1193

theorem dc_neg_of_ge_m1193 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1193)) / 16 + G / (64 * 3 ^ 1193))
        + epeakE s 1193)
    (hs : 3239 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1193


theorem threshold_m1194 : epeakE 3242 1194 < (1 + (8 / 3) * (2 / 3) ^ 1194) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3242) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3242) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3242 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1193) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1194) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1195) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1194) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1194 {s : ℕ} (hs : 3242 ≤ s) :
    epeakE s 1194 < (1 + (8 / 3) * (2 / 3) ^ 1194) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1194

theorem dc_neg_of_ge_m1194 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1194)) / 16 + G / (64 * 3 ^ 1194))
        + epeakE s 1194)
    (hs : 3242 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1194


theorem threshold_m1195 : epeakE 3245 1195 < (1 + (8 / 3) * (2 / 3) ^ 1195) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3245) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3245) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3245 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1194) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1195) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1196) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1195) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1195 {s : ℕ} (hs : 3245 ≤ s) :
    epeakE s 1195 < (1 + (8 / 3) * (2 / 3) ^ 1195) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1195

theorem dc_neg_of_ge_m1195 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1195)) / 16 + G / (64 * 3 ^ 1195))
        + epeakE s 1195)
    (hs : 3245 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1195


theorem threshold_m1196 : epeakE 3247 1196 < (1 + (8 / 3) * (2 / 3) ^ 1196) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3247) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3247) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3247 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1195) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1196) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1197) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1196) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1196 {s : ℕ} (hs : 3247 ≤ s) :
    epeakE s 1196 < (1 + (8 / 3) * (2 / 3) ^ 1196) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1196

theorem dc_neg_of_ge_m1196 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1196)) / 16 + G / (64 * 3 ^ 1196))
        + epeakE s 1196)
    (hs : 3247 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1196


theorem threshold_m1197 : epeakE 3250 1197 < (1 + (8 / 3) * (2 / 3) ^ 1197) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3250) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3250) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3250 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1196) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1197) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1198) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1197) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1197 {s : ℕ} (hs : 3250 ≤ s) :
    epeakE s 1197 < (1 + (8 / 3) * (2 / 3) ^ 1197) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1197

theorem dc_neg_of_ge_m1197 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1197)) / 16 + G / (64 * 3 ^ 1197))
        + epeakE s 1197)
    (hs : 3250 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1197


theorem threshold_m1198 : epeakE 3253 1198 < (1 + (8 / 3) * (2 / 3) ^ 1198) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3253) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3253) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3253 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1197) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1198) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1199) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1198) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1198 {s : ℕ} (hs : 3253 ≤ s) :
    epeakE s 1198 < (1 + (8 / 3) * (2 / 3) ^ 1198) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1198

theorem dc_neg_of_ge_m1198 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1198)) / 16 + G / (64 * 3 ^ 1198))
        + epeakE s 1198)
    (hs : 3253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1198


theorem threshold_m1199 : epeakE 3256 1199 < (1 + (8 / 3) * (2 / 3) ^ 1199) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3256) = (((108 / 125 : ℝ)) ^ 128) ^ 25 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3256) = (((2 / 3 : ℝ)) ^ 128) ^ 25 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3256 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1198) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1199) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1200) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1199) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1199 {s : ℕ} (hs : 3256 ≤ s) :
    epeakE s 1199 < (1 + (8 / 3) * (2 / 3) ^ 1199) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1199

theorem dc_neg_of_ge_m1199 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1199)) / 16 + G / (64 * 3 ^ 1199))
        + epeakE s 1199)
    (hs : 3256 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1199


end CollatzConjecture.EPeakDcThresholdsExt149
