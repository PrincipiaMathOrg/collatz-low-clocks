import Collatz.Community.Ledger.EPeakDcThresholdsExt277

/- [lean-e] dc sign thresholds m=2312..2319 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt277; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt289

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2312 : epeakE 6271 2312 < (1 + (8 / 3) * (2 / 3) ^ 2312) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6271) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6271) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6271 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2311) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2312) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2313) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2312) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2312 {s : ℕ} (hs : 6271 ≤ s) :
    epeakE s 2312 < (1 + (8 / 3) * (2 / 3) ^ 2312) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2312

theorem dc_neg_of_ge_m2312 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2312)) / 16 + G / (64 * 3 ^ 2312))
        + epeakE s 2312)
    (hs : 6271 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2312

theorem threshold_m2313 : epeakE 6274 2313 < (1 + (8 / 3) * (2 / 3) ^ 2313) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6274) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6274) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6274 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2312) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2313) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2314) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2313) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2313 {s : ℕ} (hs : 6274 ≤ s) :
    epeakE s 2313 < (1 + (8 / 3) * (2 / 3) ^ 2313) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2313

theorem dc_neg_of_ge_m2313 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2313)) / 16 + G / (64 * 3 ^ 2313))
        + epeakE s 2313)
    (hs : 6274 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2313

theorem threshold_m2314 : epeakE 6277 2314 < (1 + (8 / 3) * (2 / 3) ^ 2314) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6277) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6277) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6277 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2313) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2314) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2315) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2314) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2314 {s : ℕ} (hs : 6277 ≤ s) :
    epeakE s 2314 < (1 + (8 / 3) * (2 / 3) ^ 2314) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2314

theorem dc_neg_of_ge_m2314 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2314)) / 16 + G / (64 * 3 ^ 2314))
        + epeakE s 2314)
    (hs : 6277 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2314

theorem threshold_m2315 : epeakE 6279 2315 < (1 + (8 / 3) * (2 / 3) ^ 2315) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6279) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6279) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6279 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2314) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2315) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2316) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2315) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2315 {s : ℕ} (hs : 6279 ≤ s) :
    epeakE s 2315 < (1 + (8 / 3) * (2 / 3) ^ 2315) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2315

theorem dc_neg_of_ge_m2315 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2315)) / 16 + G / (64 * 3 ^ 2315))
        + epeakE s 2315)
    (hs : 6279 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2315

theorem threshold_m2316 : epeakE 6282 2316 < (1 + (8 / 3) * (2 / 3) ^ 2316) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6282) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6282) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6282 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2315) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2316) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2317) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2316) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2316 {s : ℕ} (hs : 6282 ≤ s) :
    epeakE s 2316 < (1 + (8 / 3) * (2 / 3) ^ 2316) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2316

theorem dc_neg_of_ge_m2316 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2316)) / 16 + G / (64 * 3 ^ 2316))
        + epeakE s 2316)
    (hs : 6282 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2316

theorem threshold_m2317 : epeakE 6285 2317 < (1 + (8 / 3) * (2 / 3) ^ 2317) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6285) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6285) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6285 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2316) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2317) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2318) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2317) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2317 {s : ℕ} (hs : 6285 ≤ s) :
    epeakE s 2317 < (1 + (8 / 3) * (2 / 3) ^ 2317) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2317

theorem dc_neg_of_ge_m2317 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2317)) / 16 + G / (64 * 3 ^ 2317))
        + epeakE s 2317)
    (hs : 6285 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2317

theorem threshold_m2318 : epeakE 6288 2318 < (1 + (8 / 3) * (2 / 3) ^ 2318) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6288) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6288) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6288 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2317) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2318) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2319) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2318) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2318 {s : ℕ} (hs : 6288 ≤ s) :
    epeakE s 2318 < (1 + (8 / 3) * (2 / 3) ^ 2318) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2318

theorem dc_neg_of_ge_m2318 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2318)) / 16 + G / (64 * 3 ^ 2318))
        + epeakE s 2318)
    (hs : 6288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2318

theorem threshold_m2319 : epeakE 6290 2319 < (1 + (8 / 3) * (2 / 3) ^ 2319) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6290) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6290) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6290 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2318) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2319) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2320) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2319) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2319 {s : ℕ} (hs : 6290 ≤ s) :
    epeakE s 2319 < (1 + (8 / 3) * (2 / 3) ^ 2319) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2319

theorem dc_neg_of_ge_m2319 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2319)) / 16 + G / (64 * 3 ^ 2319))
        + epeakE s 2319)
    (hs : 6290 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2319

end CollatzConjecture.EPeakDcThresholdsExt289
