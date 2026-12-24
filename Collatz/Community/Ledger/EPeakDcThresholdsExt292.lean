import Collatz.Community.Ledger.EPeakDcThresholdsExt283

-- dc thresholds, importing landed Ext283. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt292

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2336 : epeakE 6336 2336 < (1 + (8 / 3) * (2 / 3) ^ 2336) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6336) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6336) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6336 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2335) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2336) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2337) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2336) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2336 {s : ℕ} (hs : 6336 ≤ s) :
    epeakE s 2336 < (1 + (8 / 3) * (2 / 3) ^ 2336) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2336
theorem dc_neg_of_ge_m2336 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2336)) / 16 + G / (64 * 3 ^ 2336)) + epeakE s 2336)
    (hs : 6336 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2336


theorem threshold_m2337 : epeakE 6339 2337 < (1 + (8 / 3) * (2 / 3) ^ 2337) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6339) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6339) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6339 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2336) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2337) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2338) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2337) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2337 {s : ℕ} (hs : 6339 ≤ s) :
    epeakE s 2337 < (1 + (8 / 3) * (2 / 3) ^ 2337) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2337
theorem dc_neg_of_ge_m2337 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2337)) / 16 + G / (64 * 3 ^ 2337)) + epeakE s 2337)
    (hs : 6339 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2337


theorem threshold_m2338 : epeakE 6342 2338 < (1 + (8 / 3) * (2 / 3) ^ 2338) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6342) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6342) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6342 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2337) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2338) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2339) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2338) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2338 {s : ℕ} (hs : 6342 ≤ s) :
    epeakE s 2338 < (1 + (8 / 3) * (2 / 3) ^ 2338) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2338
theorem dc_neg_of_ge_m2338 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2338)) / 16 + G / (64 * 3 ^ 2338)) + epeakE s 2338)
    (hs : 6342 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2338


theorem threshold_m2339 : epeakE 6344 2339 < (1 + (8 / 3) * (2 / 3) ^ 2339) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6344) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6344) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6344 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2338) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2339) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2340) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2339) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2339 {s : ℕ} (hs : 6344 ≤ s) :
    epeakE s 2339 < (1 + (8 / 3) * (2 / 3) ^ 2339) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2339
theorem dc_neg_of_ge_m2339 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2339)) / 16 + G / (64 * 3 ^ 2339)) + epeakE s 2339)
    (hs : 6344 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2339


theorem threshold_m2340 : epeakE 6347 2340 < (1 + (8 / 3) * (2 / 3) ^ 2340) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6347) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6347) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6347 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2339) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2340) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2341) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2340) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2340 {s : ℕ} (hs : 6347 ≤ s) :
    epeakE s 2340 < (1 + (8 / 3) * (2 / 3) ^ 2340) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2340
theorem dc_neg_of_ge_m2340 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2340)) / 16 + G / (64 * 3 ^ 2340)) + epeakE s 2340)
    (hs : 6347 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2340


theorem threshold_m2341 : epeakE 6350 2341 < (1 + (8 / 3) * (2 / 3) ^ 2341) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6350) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6350) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6350 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2340) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2341) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2342) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2341) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2341 {s : ℕ} (hs : 6350 ≤ s) :
    epeakE s 2341 < (1 + (8 / 3) * (2 / 3) ^ 2341) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2341
theorem dc_neg_of_ge_m2341 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2341)) / 16 + G / (64 * 3 ^ 2341)) + epeakE s 2341)
    (hs : 6350 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2341


theorem threshold_m2342 : epeakE 6353 2342 < (1 + (8 / 3) * (2 / 3) ^ 2342) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6353) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6353) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6353 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2341) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2342) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2343) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2342) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2342 {s : ℕ} (hs : 6353 ≤ s) :
    epeakE s 2342 < (1 + (8 / 3) * (2 / 3) ^ 2342) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2342
theorem dc_neg_of_ge_m2342 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2342)) / 16 + G / (64 * 3 ^ 2342)) + epeakE s 2342)
    (hs : 6353 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2342


theorem threshold_m2343 : epeakE 6355 2343 < (1 + (8 / 3) * (2 / 3) ^ 2343) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6355) = ((((108 / 125 : ℝ))) ^ 128) ^ 49 * (((108 / 125 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6355) = ((((2 / 3 : ℝ))) ^ 128) ^ 49 * (((2 / 3 : ℝ))) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6355 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2342) = ((((2 : ℝ))) ^ 128) ^ 18 * (((2 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2343) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2344) = ((((3 : ℝ))) ^ 128) ^ 18 * (((3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2343) = ((((2 / 3 : ℝ))) ^ 128) ^ 18 * (((2 / 3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2343 {s : ℕ} (hs : 6355 ≤ s) :
    epeakE s 2343 < (1 + (8 / 3) * (2 / 3) ^ 2343) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2343
theorem dc_neg_of_ge_m2343 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2343)) / 16 + G / (64 * 3 ^ 2343)) + epeakE s 2343)
    (hs : 6355 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2343


end CollatzConjecture.EPeakDcThresholdsExt292
