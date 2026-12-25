import Collatz.Community.Ledger.EPeakDcThresholdsExt262

-- [lean-e] dc sign thresholds m=2344..2351 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt262; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt293

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2344 : epeakE 6358 2344 < (1 + (8 / 3) * (2 / 3) ^ 2344) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6358) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6358) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6358 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2343) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2344) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2345) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2344) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2344 {s : ℕ} (hs : 6358 ≤ s) :
    epeakE s 2344 < (1 + (8 / 3) * (2 / 3) ^ 2344) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2344

theorem dc_neg_of_ge_m2344 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2344)) / 16 + G / (64 * 3 ^ 2344))
        + epeakE s 2344)
    (hs : 6358 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2344


theorem threshold_m2345 : epeakE 6361 2345 < (1 + (8 / 3) * (2 / 3) ^ 2345) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6361) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6361) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6361 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2344) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2345) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2346) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2345) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2345 {s : ℕ} (hs : 6361 ≤ s) :
    epeakE s 2345 < (1 + (8 / 3) * (2 / 3) ^ 2345) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2345

theorem dc_neg_of_ge_m2345 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2345)) / 16 + G / (64 * 3 ^ 2345))
        + epeakE s 2345)
    (hs : 6361 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2345


theorem threshold_m2346 : epeakE 6363 2346 < (1 + (8 / 3) * (2 / 3) ^ 2346) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6363) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6363) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6363 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2345) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2346) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2347) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2346) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2346 {s : ℕ} (hs : 6363 ≤ s) :
    epeakE s 2346 < (1 + (8 / 3) * (2 / 3) ^ 2346) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2346

theorem dc_neg_of_ge_m2346 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2346)) / 16 + G / (64 * 3 ^ 2346))
        + epeakE s 2346)
    (hs : 6363 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2346


theorem threshold_m2347 : epeakE 6366 2347 < (1 + (8 / 3) * (2 / 3) ^ 2347) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6366) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6366) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6366 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2346) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2347) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2348) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2347) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2347 {s : ℕ} (hs : 6366 ≤ s) :
    epeakE s 2347 < (1 + (8 / 3) * (2 / 3) ^ 2347) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2347

theorem dc_neg_of_ge_m2347 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2347)) / 16 + G / (64 * 3 ^ 2347))
        + epeakE s 2347)
    (hs : 6366 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2347


theorem threshold_m2348 : epeakE 6369 2348 < (1 + (8 / 3) * (2 / 3) ^ 2348) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6369) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6369) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6369 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2347) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2348) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2349) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2348) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2348 {s : ℕ} (hs : 6369 ≤ s) :
    epeakE s 2348 < (1 + (8 / 3) * (2 / 3) ^ 2348) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2348

theorem dc_neg_of_ge_m2348 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2348)) / 16 + G / (64 * 3 ^ 2348))
        + epeakE s 2348)
    (hs : 6369 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2348


theorem threshold_m2349 : epeakE 6372 2349 < (1 + (8 / 3) * (2 / 3) ^ 2349) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6372) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6372) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6372 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2348) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2349) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2350) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2349) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2349 {s : ℕ} (hs : 6372 ≤ s) :
    epeakE s 2349 < (1 + (8 / 3) * (2 / 3) ^ 2349) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2349

theorem dc_neg_of_ge_m2349 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2349)) / 16 + G / (64 * 3 ^ 2349))
        + epeakE s 2349)
    (hs : 6372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2349


theorem threshold_m2350 : epeakE 6374 2350 < (1 + (8 / 3) * (2 / 3) ^ 2350) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6374) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6374) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6374 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2349) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2350) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2351) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2350) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2350 {s : ℕ} (hs : 6374 ≤ s) :
    epeakE s 2350 < (1 + (8 / 3) * (2 / 3) ^ 2350) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2350

theorem dc_neg_of_ge_m2350 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2350)) / 16 + G / (64 * 3 ^ 2350))
        + epeakE s 2350)
    (hs : 6374 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2350


theorem threshold_m2351 : epeakE 6377 2351 < (1 + (8 / 3) * (2 / 3) ^ 2351) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6377) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6377) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6377 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2350) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2351) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2352) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2351) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2351 {s : ℕ} (hs : 6377 ≤ s) :
    epeakE s 2351 < (1 + (8 / 3) * (2 / 3) ^ 2351) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2351

theorem dc_neg_of_ge_m2351 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2351)) / 16 + G / (64 * 3 ^ 2351))
        + epeakE s 2351)
    (hs : 6377 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2351


end CollatzConjecture.EPeakDcThresholdsExt293
