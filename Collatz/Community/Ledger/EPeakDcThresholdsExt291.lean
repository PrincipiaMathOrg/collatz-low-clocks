import Collatz.Community.Ledger.EPeakDcThresholdsExt276

/- [lean-e] dc sign thresholds m=2328..2335 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt291

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2328 : epeakE 6315 2328 < (1 + (8 / 3) * (2 / 3) ^ 2328) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6315) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6315) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6315 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2327) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2328) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2329) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2328) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2328 {s : ℕ} (hs : 6315 ≤ s) :
    epeakE s 2328 < (1 + (8 / 3) * (2 / 3) ^ 2328) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2328

theorem dc_neg_of_ge_m2328 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2328)) / 16 + G / (64 * 3 ^ 2328))
        + epeakE s 2328)
    (hs : 6315 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2328

theorem threshold_m2329 : epeakE 6317 2329 < (1 + (8 / 3) * (2 / 3) ^ 2329) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6317) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6317) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6317 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2328) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2329) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2330) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2329) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2329 {s : ℕ} (hs : 6317 ≤ s) :
    epeakE s 2329 < (1 + (8 / 3) * (2 / 3) ^ 2329) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2329

theorem dc_neg_of_ge_m2329 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2329)) / 16 + G / (64 * 3 ^ 2329))
        + epeakE s 2329)
    (hs : 6317 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2329

theorem threshold_m2330 : epeakE 6320 2330 < (1 + (8 / 3) * (2 / 3) ^ 2330) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6320) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6320) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6320 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2329) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2330) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2331) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2330) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2330 {s : ℕ} (hs : 6320 ≤ s) :
    epeakE s 2330 < (1 + (8 / 3) * (2 / 3) ^ 2330) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2330

theorem dc_neg_of_ge_m2330 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2330)) / 16 + G / (64 * 3 ^ 2330))
        + epeakE s 2330)
    (hs : 6320 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2330

theorem threshold_m2331 : epeakE 6323 2331 < (1 + (8 / 3) * (2 / 3) ^ 2331) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6323) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6323) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6323 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2330) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2331) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2332) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2331) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2331 {s : ℕ} (hs : 6323 ≤ s) :
    epeakE s 2331 < (1 + (8 / 3) * (2 / 3) ^ 2331) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2331

theorem dc_neg_of_ge_m2331 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2331)) / 16 + G / (64 * 3 ^ 2331))
        + epeakE s 2331)
    (hs : 6323 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2331

theorem threshold_m2332 : epeakE 6325 2332 < (1 + (8 / 3) * (2 / 3) ^ 2332) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6325) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6325) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6325 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2331) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2332) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2333) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2332) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2332 {s : ℕ} (hs : 6325 ≤ s) :
    epeakE s 2332 < (1 + (8 / 3) * (2 / 3) ^ 2332) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2332

theorem dc_neg_of_ge_m2332 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2332)) / 16 + G / (64 * 3 ^ 2332))
        + epeakE s 2332)
    (hs : 6325 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2332

theorem threshold_m2333 : epeakE 6328 2333 < (1 + (8 / 3) * (2 / 3) ^ 2333) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6328) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6328) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6328 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2332) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2333) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2334) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2333) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2333 {s : ℕ} (hs : 6328 ≤ s) :
    epeakE s 2333 < (1 + (8 / 3) * (2 / 3) ^ 2333) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2333

theorem dc_neg_of_ge_m2333 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2333)) / 16 + G / (64 * 3 ^ 2333))
        + epeakE s 2333)
    (hs : 6328 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2333

theorem threshold_m2334 : epeakE 6331 2334 < (1 + (8 / 3) * (2 / 3) ^ 2334) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6331) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6331) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6331 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2333) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2334) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2335) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2334) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2334 {s : ℕ} (hs : 6331 ≤ s) :
    epeakE s 2334 < (1 + (8 / 3) * (2 / 3) ^ 2334) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2334

theorem dc_neg_of_ge_m2334 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2334)) / 16 + G / (64 * 3 ^ 2334))
        + epeakE s 2334)
    (hs : 6331 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2334

theorem threshold_m2335 : epeakE 6334 2335 < (1 + (8 / 3) * (2 / 3) ^ 2335) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6334) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6334) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6334 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2334) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2335) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2336) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2335) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2335 {s : ℕ} (hs : 6334 ≤ s) :
    epeakE s 2335 < (1 + (8 / 3) * (2 / 3) ^ 2335) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2335

theorem dc_neg_of_ge_m2335 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2335)) / 16 + G / (64 * 3 ^ 2335))
        + epeakE s 2335)
    (hs : 6334 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2335

end CollatzConjecture.EPeakDcThresholdsExt291
