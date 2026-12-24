import Collatz.Community.Ledger.EPeakDcThresholdsExt266

-- [lean-e] dc sign thresholds m=2224..2231 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt266; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt278

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2224 : epeakE 6033 2224 < (1 + (8 / 3) * (2 / 3) ^ 2224) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6033) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6033) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6033 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2223) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2224) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2225) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2224) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2224 {s : ℕ} (hs : 6033 ≤ s) :
    epeakE s 2224 < (1 + (8 / 3) * (2 / 3) ^ 2224) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2224

theorem dc_neg_of_ge_m2224 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2224)) / 16 + G / (64 * 3 ^ 2224))
        + epeakE s 2224)
    (hs : 6033 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2224


theorem threshold_m2225 : epeakE 6036 2225 < (1 + (8 / 3) * (2 / 3) ^ 2225) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6036) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6036) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6036 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2224) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2225) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2226) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2225) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2225 {s : ℕ} (hs : 6036 ≤ s) :
    epeakE s 2225 < (1 + (8 / 3) * (2 / 3) ^ 2225) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2225

theorem dc_neg_of_ge_m2225 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2225)) / 16 + G / (64 * 3 ^ 2225))
        + epeakE s 2225)
    (hs : 6036 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2225


theorem threshold_m2226 : epeakE 6038 2226 < (1 + (8 / 3) * (2 / 3) ^ 2226) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6038) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6038) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6038 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2225) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2226) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2227) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2226) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2226 {s : ℕ} (hs : 6038 ≤ s) :
    epeakE s 2226 < (1 + (8 / 3) * (2 / 3) ^ 2226) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2226

theorem dc_neg_of_ge_m2226 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2226)) / 16 + G / (64 * 3 ^ 2226))
        + epeakE s 2226)
    (hs : 6038 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2226


theorem threshold_m2227 : epeakE 6041 2227 < (1 + (8 / 3) * (2 / 3) ^ 2227) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6041) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6041) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6041 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2226) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2227) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2228) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2227) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2227 {s : ℕ} (hs : 6041 ≤ s) :
    epeakE s 2227 < (1 + (8 / 3) * (2 / 3) ^ 2227) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2227

theorem dc_neg_of_ge_m2227 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2227)) / 16 + G / (64 * 3 ^ 2227))
        + epeakE s 2227)
    (hs : 6041 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2227


theorem threshold_m2228 : epeakE 6044 2228 < (1 + (8 / 3) * (2 / 3) ^ 2228) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6044) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6044) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6044 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2227) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2228) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2229) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2228) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2228 {s : ℕ} (hs : 6044 ≤ s) :
    epeakE s 2228 < (1 + (8 / 3) * (2 / 3) ^ 2228) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2228

theorem dc_neg_of_ge_m2228 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2228)) / 16 + G / (64 * 3 ^ 2228))
        + epeakE s 2228)
    (hs : 6044 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2228


theorem threshold_m2229 : epeakE 6046 2229 < (1 + (8 / 3) * (2 / 3) ^ 2229) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6046) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6046) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6046 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2228) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2229) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2230) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2229) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2229 {s : ℕ} (hs : 6046 ≤ s) :
    epeakE s 2229 < (1 + (8 / 3) * (2 / 3) ^ 2229) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2229

theorem dc_neg_of_ge_m2229 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2229)) / 16 + G / (64 * 3 ^ 2229))
        + epeakE s 2229)
    (hs : 6046 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2229


theorem threshold_m2230 : epeakE 6049 2230 < (1 + (8 / 3) * (2 / 3) ^ 2230) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6049) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6049) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6049 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2229) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2230) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2231) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2230) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2230 {s : ℕ} (hs : 6049 ≤ s) :
    epeakE s 2230 < (1 + (8 / 3) * (2 / 3) ^ 2230) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2230

theorem dc_neg_of_ge_m2230 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2230)) / 16 + G / (64 * 3 ^ 2230))
        + epeakE s 2230)
    (hs : 6049 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2230


theorem threshold_m2231 : epeakE 6052 2231 < (1 + (8 / 3) * (2 / 3) ^ 2231) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6052) = (((108 / 125 : ℝ)) ^ 128) ^ 47 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6052) = (((2 / 3 : ℝ)) ^ 128) ^ 47 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6052 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2230) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2231) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2232) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2231) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2231 {s : ℕ} (hs : 6052 ≤ s) :
    epeakE s 2231 < (1 + (8 / 3) * (2 / 3) ^ 2231) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2231

theorem dc_neg_of_ge_m2231 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2231)) / 16 + G / (64 * 3 ^ 2231))
        + epeakE s 2231)
    (hs : 6052 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2231


end CollatzConjecture.EPeakDcThresholdsExt278
