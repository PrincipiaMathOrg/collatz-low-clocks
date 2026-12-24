import Collatz.Community.Ledger.EPeakDcThresholdsExt57

/- [lean-e] dc sign thresholds m=464..471 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt58

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m464 : epeakE 1264 464 < (1 + (8 / 3) * (2 / 3) ^ 464) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1264) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1264) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 464) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 464) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1264 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (464 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (464 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m464 {s : ℕ} (hs : 1264 ≤ s) :
    epeakE s 464 < (1 + (8 / 3) * (2 / 3) ^ 464) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m464

theorem dc_neg_of_ge_m464 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 464)) / 16 + G / (64 * 3 ^ 464))
        + epeakE s 464)
    (hs : 1264 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m464

theorem threshold_m465 : epeakE 1267 465 < (1 + (8 / 3) * (2 / 3) ^ 465) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1267) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1267) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 465) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 465) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1267 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (465 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (465 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m465 {s : ℕ} (hs : 1267 ≤ s) :
    epeakE s 465 < (1 + (8 / 3) * (2 / 3) ^ 465) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m465

theorem dc_neg_of_ge_m465 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 465)) / 16 + G / (64 * 3 ^ 465))
        + epeakE s 465)
    (hs : 1267 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m465

theorem threshold_m466 : epeakE 1270 466 < (1 + (8 / 3) * (2 / 3) ^ 466) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1270) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1270) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 466) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 466) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1270 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (466 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (466 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m466 {s : ℕ} (hs : 1270 ≤ s) :
    epeakE s 466 < (1 + (8 / 3) * (2 / 3) ^ 466) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m466

theorem dc_neg_of_ge_m466 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 466)) / 16 + G / (64 * 3 ^ 466))
        + epeakE s 466)
    (hs : 1270 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m466

theorem threshold_m467 : epeakE 1272 467 < (1 + (8 / 3) * (2 / 3) ^ 467) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1272) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1272) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 467) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 467) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1272 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (467 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (467 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m467 {s : ℕ} (hs : 1272 ≤ s) :
    epeakE s 467 < (1 + (8 / 3) * (2 / 3) ^ 467) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m467

theorem dc_neg_of_ge_m467 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 467)) / 16 + G / (64 * 3 ^ 467))
        + epeakE s 467)
    (hs : 1272 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m467

theorem threshold_m468 : epeakE 1275 468 < (1 + (8 / 3) * (2 / 3) ^ 468) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1275) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1275) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 468) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 468) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1275 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (468 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (468 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m468 {s : ℕ} (hs : 1275 ≤ s) :
    epeakE s 468 < (1 + (8 / 3) * (2 / 3) ^ 468) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m468

theorem dc_neg_of_ge_m468 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 468)) / 16 + G / (64 * 3 ^ 468))
        + epeakE s 468)
    (hs : 1275 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m468

theorem threshold_m469 : epeakE 1278 469 < (1 + (8 / 3) * (2 / 3) ^ 469) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1278) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1278) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 469) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 469) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1278 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (469 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (469 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m469 {s : ℕ} (hs : 1278 ≤ s) :
    epeakE s 469 < (1 + (8 / 3) * (2 / 3) ^ 469) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m469

theorem dc_neg_of_ge_m469 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 469)) / 16 + G / (64 * 3 ^ 469))
        + epeakE s 469)
    (hs : 1278 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m469

theorem threshold_m470 : epeakE 1280 470 < (1 + (8 / 3) * (2 / 3) ^ 470) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1280) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1280) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 470) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 470) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1280 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (470 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (470 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m470 {s : ℕ} (hs : 1280 ≤ s) :
    epeakE s 470 < (1 + (8 / 3) * (2 / 3) ^ 470) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m470

theorem dc_neg_of_ge_m470 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 470)) / 16 + G / (64 * 3 ^ 470))
        + epeakE s 470)
    (hs : 1280 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m470

theorem threshold_m471 : epeakE 1283 471 < (1 + (8 / 3) * (2 / 3) ^ 471) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1283) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1283) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 471) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 471) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1283 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (471 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (471 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m471 {s : ℕ} (hs : 1283 ≤ s) :
    epeakE s 471 < (1 + (8 / 3) * (2 / 3) ^ 471) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m471

theorem dc_neg_of_ge_m471 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 471)) / 16 + G / (64 * 3 ^ 471))
        + epeakE s 471)
    (hs : 1283 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m471

end CollatzConjecture.EPeakDcThresholdsExt58
