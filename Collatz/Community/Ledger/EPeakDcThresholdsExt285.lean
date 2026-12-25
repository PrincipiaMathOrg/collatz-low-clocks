import Collatz.Community.Ledger.EPeakDcThresholdsExt301

-- [lean-e] dc sign thresholds m=2280..2287 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt301; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt285

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2280 : epeakE 6185 2280 < (1 + (8 / 3) * (2 / 3) ^ 2280) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6185) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6185) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6185 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2279) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2280) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2281) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2280) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2280 {s : ℕ} (hs : 6185 ≤ s) :
    epeakE s 2280 < (1 + (8 / 3) * (2 / 3) ^ 2280) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2280

theorem dc_neg_of_ge_m2280 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2280)) / 16 + G / (64 * 3 ^ 2280))
        + epeakE s 2280)
    (hs : 6185 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2280


theorem threshold_m2281 : epeakE 6187 2281 < (1 + (8 / 3) * (2 / 3) ^ 2281) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6187) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6187) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6187 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2280) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2281) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2282) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2281) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2281 {s : ℕ} (hs : 6187 ≤ s) :
    epeakE s 2281 < (1 + (8 / 3) * (2 / 3) ^ 2281) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2281

theorem dc_neg_of_ge_m2281 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2281)) / 16 + G / (64 * 3 ^ 2281))
        + epeakE s 2281)
    (hs : 6187 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2281


theorem threshold_m2282 : epeakE 6190 2282 < (1 + (8 / 3) * (2 / 3) ^ 2282) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6190) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6190) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6190 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2281) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2282) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2283) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2282) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2282 {s : ℕ} (hs : 6190 ≤ s) :
    epeakE s 2282 < (1 + (8 / 3) * (2 / 3) ^ 2282) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2282

theorem dc_neg_of_ge_m2282 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2282)) / 16 + G / (64 * 3 ^ 2282))
        + epeakE s 2282)
    (hs : 6190 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2282


theorem threshold_m2283 : epeakE 6193 2283 < (1 + (8 / 3) * (2 / 3) ^ 2283) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6193) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6193) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6193 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2282) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2283) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2284) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2283) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2283 {s : ℕ} (hs : 6193 ≤ s) :
    epeakE s 2283 < (1 + (8 / 3) * (2 / 3) ^ 2283) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2283

theorem dc_neg_of_ge_m2283 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2283)) / 16 + G / (64 * 3 ^ 2283))
        + epeakE s 2283)
    (hs : 6193 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2283


theorem threshold_m2284 : epeakE 6195 2284 < (1 + (8 / 3) * (2 / 3) ^ 2284) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6195) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6195) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6195 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2283) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2284) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2285) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2284) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2284 {s : ℕ} (hs : 6195 ≤ s) :
    epeakE s 2284 < (1 + (8 / 3) * (2 / 3) ^ 2284) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2284

theorem dc_neg_of_ge_m2284 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2284)) / 16 + G / (64 * 3 ^ 2284))
        + epeakE s 2284)
    (hs : 6195 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2284


theorem threshold_m2285 : epeakE 6198 2285 < (1 + (8 / 3) * (2 / 3) ^ 2285) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6198) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6198) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6198 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2284) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2285) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2286) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2285) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2285 {s : ℕ} (hs : 6198 ≤ s) :
    epeakE s 2285 < (1 + (8 / 3) * (2 / 3) ^ 2285) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2285

theorem dc_neg_of_ge_m2285 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2285)) / 16 + G / (64 * 3 ^ 2285))
        + epeakE s 2285)
    (hs : 6198 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2285


theorem threshold_m2286 : epeakE 6201 2286 < (1 + (8 / 3) * (2 / 3) ^ 2286) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6201) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6201) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6201 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2285) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2286) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2287) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2286) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2286 {s : ℕ} (hs : 6201 ≤ s) :
    epeakE s 2286 < (1 + (8 / 3) * (2 / 3) ^ 2286) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2286

theorem dc_neg_of_ge_m2286 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2286)) / 16 + G / (64 * 3 ^ 2286))
        + epeakE s 2286)
    (hs : 6201 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2286


theorem threshold_m2287 : epeakE 6204 2287 < (1 + (8 / 3) * (2 / 3) ^ 2287) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6204) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6204) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6204 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2286) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2287) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2288) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2287) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2287 {s : ℕ} (hs : 6204 ≤ s) :
    epeakE s 2287 < (1 + (8 / 3) * (2 / 3) ^ 2287) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2287

theorem dc_neg_of_ge_m2287 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2287)) / 16 + G / (64 * 3 ^ 2287))
        + epeakE s 2287)
    (hs : 6204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2287


end CollatzConjecture.EPeakDcThresholdsExt285
