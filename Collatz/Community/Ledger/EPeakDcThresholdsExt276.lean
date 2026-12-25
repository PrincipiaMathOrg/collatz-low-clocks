import Collatz.Community.Ledger.EPeakDcThresholdsExt254

/- [lean-e] dc sign thresholds m=2208..2215 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt276

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2208 : epeakE 5989 2208 < (1 + (8 / 3) * (2 / 3) ^ 2208) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5989) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5989) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5989 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2207) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2208) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2209) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2208) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2208 {s : ℕ} (hs : 5989 ≤ s) :
    epeakE s 2208 < (1 + (8 / 3) * (2 / 3) ^ 2208) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2208

theorem dc_neg_of_ge_m2208 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2208)) / 16 + G / (64 * 3 ^ 2208))
        + epeakE s 2208)
    (hs : 5989 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2208

theorem threshold_m2209 : epeakE 5992 2209 < (1 + (8 / 3) * (2 / 3) ^ 2209) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5992) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5992) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5992 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2208) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2209) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2210) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2209) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2209 {s : ℕ} (hs : 5992 ≤ s) :
    epeakE s 2209 < (1 + (8 / 3) * (2 / 3) ^ 2209) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2209

theorem dc_neg_of_ge_m2209 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2209)) / 16 + G / (64 * 3 ^ 2209))
        + epeakE s 2209)
    (hs : 5992 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2209

theorem threshold_m2210 : epeakE 5995 2210 < (1 + (8 / 3) * (2 / 3) ^ 2210) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5995) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5995) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5995 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2209) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2210) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2211) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2210) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2210 {s : ℕ} (hs : 5995 ≤ s) :
    epeakE s 2210 < (1 + (8 / 3) * (2 / 3) ^ 2210) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2210

theorem dc_neg_of_ge_m2210 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2210)) / 16 + G / (64 * 3 ^ 2210))
        + epeakE s 2210)
    (hs : 5995 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2210

theorem threshold_m2211 : epeakE 5998 2211 < (1 + (8 / 3) * (2 / 3) ^ 2211) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5998) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5998) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5998 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2210) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2211) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2212) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2211) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2211 {s : ℕ} (hs : 5998 ≤ s) :
    epeakE s 2211 < (1 + (8 / 3) * (2 / 3) ^ 2211) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2211

theorem dc_neg_of_ge_m2211 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2211)) / 16 + G / (64 * 3 ^ 2211))
        + epeakE s 2211)
    (hs : 5998 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2211

theorem threshold_m2212 : epeakE 6000 2212 < (1 + (8 / 3) * (2 / 3) ^ 2212) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6000) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6000) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6000 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2211) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2212) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2213) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2212) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2212 {s : ℕ} (hs : 6000 ≤ s) :
    epeakE s 2212 < (1 + (8 / 3) * (2 / 3) ^ 2212) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2212

theorem dc_neg_of_ge_m2212 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2212)) / 16 + G / (64 * 3 ^ 2212))
        + epeakE s 2212)
    (hs : 6000 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2212

theorem threshold_m2213 : epeakE 6003 2213 < (1 + (8 / 3) * (2 / 3) ^ 2213) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6003) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6003) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6003 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2212) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2213) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2214) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2213) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2213 {s : ℕ} (hs : 6003 ≤ s) :
    epeakE s 2213 < (1 + (8 / 3) * (2 / 3) ^ 2213) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2213

theorem dc_neg_of_ge_m2213 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2213)) / 16 + G / (64 * 3 ^ 2213))
        + epeakE s 2213)
    (hs : 6003 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2213

theorem threshold_m2214 : epeakE 6006 2214 < (1 + (8 / 3) * (2 / 3) ^ 2214) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6006) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6006) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6006 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2213) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2214) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2215) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2214) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2214 {s : ℕ} (hs : 6006 ≤ s) :
    epeakE s 2214 < (1 + (8 / 3) * (2 / 3) ^ 2214) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2214

theorem dc_neg_of_ge_m2214 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2214)) / 16 + G / (64 * 3 ^ 2214))
        + epeakE s 2214)
    (hs : 6006 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2214

theorem threshold_m2215 : epeakE 6008 2215 < (1 + (8 / 3) * (2 / 3) ^ 2215) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6008) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6008) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6008 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2214) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2215) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2216) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2215) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2215 {s : ℕ} (hs : 6008 ≤ s) :
    epeakE s 2215 < (1 + (8 / 3) * (2 / 3) ^ 2215) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2215

theorem dc_neg_of_ge_m2215 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2215)) / 16 + G / (64 * 3 ^ 2215))
        + epeakE s 2215)
    (hs : 6008 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2215

end CollatzConjecture.EPeakDcThresholdsExt276
