import Collatz.Community.Ledger.EPeakDcThresholdsExt264

-- [lean-e] dc sign thresholds m=2192..2199 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt264; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt274

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2192 : epeakE 5946 2192 < (1 + (8 / 3) * (2 / 3) ^ 2192) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5946) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5946) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5948) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2191) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2192) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2193) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2192) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2192 {s : ℕ} (hs : 5946 ≤ s) :
    epeakE s 2192 < (1 + (8 / 3) * (2 / 3) ^ 2192) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2192

theorem dc_neg_of_ge_m2192 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2192)) / 16 + G / (64 * 3 ^ 2192))
        + epeakE s 2192)
    (hs : 5946 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2192

theorem threshold_m2193 : epeakE 5949 2193 < (1 + (8 / 3) * (2 / 3) ^ 2193) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5949) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5949) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5951) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2192) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2193) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2194) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2193) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2193 {s : ℕ} (hs : 5949 ≤ s) :
    epeakE s 2193 < (1 + (8 / 3) * (2 / 3) ^ 2193) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2193

theorem dc_neg_of_ge_m2193 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2193)) / 16 + G / (64 * 3 ^ 2193))
        + epeakE s 2193)
    (hs : 5949 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2193

theorem threshold_m2194 : epeakE 5952 2194 < (1 + (8 / 3) * (2 / 3) ^ 2194) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5952) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5952) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5954) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2193) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2194) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2195) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2194) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2194 {s : ℕ} (hs : 5952 ≤ s) :
    epeakE s 2194 < (1 + (8 / 3) * (2 / 3) ^ 2194) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2194

theorem dc_neg_of_ge_m2194 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2194)) / 16 + G / (64 * 3 ^ 2194))
        + epeakE s 2194)
    (hs : 5952 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2194

theorem threshold_m2195 : epeakE 5954 2195 < (1 + (8 / 3) * (2 / 3) ^ 2195) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5954) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5954) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5956) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2194) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2195) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2196) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2195) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2195 {s : ℕ} (hs : 5954 ≤ s) :
    epeakE s 2195 < (1 + (8 / 3) * (2 / 3) ^ 2195) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2195

theorem dc_neg_of_ge_m2195 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2195)) / 16 + G / (64 * 3 ^ 2195))
        + epeakE s 2195)
    (hs : 5954 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2195

theorem threshold_m2196 : epeakE 5957 2196 < (1 + (8 / 3) * (2 / 3) ^ 2196) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5957) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5957) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5959) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2195) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2196) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2197) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2196) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2196 {s : ℕ} (hs : 5957 ≤ s) :
    epeakE s 2196 < (1 + (8 / 3) * (2 / 3) ^ 2196) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2196

theorem dc_neg_of_ge_m2196 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2196)) / 16 + G / (64 * 3 ^ 2196))
        + epeakE s 2196)
    (hs : 5957 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2196

theorem threshold_m2197 : epeakE 5960 2197 < (1 + (8 / 3) * (2 / 3) ^ 2197) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5960) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5960) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5962) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2196) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2197) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2198) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2197) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2197 {s : ℕ} (hs : 5960 ≤ s) :
    epeakE s 2197 < (1 + (8 / 3) * (2 / 3) ^ 2197) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2197

theorem dc_neg_of_ge_m2197 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2197)) / 16 + G / (64 * 3 ^ 2197))
        + epeakE s 2197)
    (hs : 5960 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2197

theorem threshold_m2198 : epeakE 5962 2198 < (1 + (8 / 3) * (2 / 3) ^ 2198) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5962) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5962) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5964) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2197) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2198) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2199) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2198) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2198 {s : ℕ} (hs : 5962 ≤ s) :
    epeakE s 2198 < (1 + (8 / 3) * (2 / 3) ^ 2198) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2198

theorem dc_neg_of_ge_m2198 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2198)) / 16 + G / (64 * 3 ^ 2198))
        + epeakE s 2198)
    (hs : 5962 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2198

theorem threshold_m2199 : epeakE 5965 2199 < (1 + (8 / 3) * (2 / 3) ^ 2199) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5965) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5965) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5967) = (((2 : ℝ)) ^ 128) ^ 46 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2198) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2199) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2200) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2199) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2199 {s : ℕ} (hs : 5965 ≤ s) :
    epeakE s 2199 < (1 + (8 / 3) * (2 / 3) ^ 2199) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2199

theorem dc_neg_of_ge_m2199 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2199)) / 16 + G / (64 * 3 ^ 2199))
        + epeakE s 2199)
    (hs : 5965 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2199

end CollatzConjecture.EPeakDcThresholdsExt274
