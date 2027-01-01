import Collatz.Community.Ledger.EPeakDcThresholdsExt158

/- [lean-e] dc sign thresholds m=1272..1279 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt159

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1272 : epeakE 3453 1272 < (1 + (8 / 3) * (2 / 3) ^ 1272) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3453) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3453) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3453 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1271) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1272) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1273) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1272) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1272 {s : ℕ} (hs : 3453 ≤ s) :
    epeakE s 1272 < (1 + (8 / 3) * (2 / 3) ^ 1272) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1272

theorem dc_neg_of_ge_m1272 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1272)) / 16 + G / (64 * 3 ^ 1272))
        + epeakE s 1272)
    (hs : 3453 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1272

theorem threshold_m1273 : epeakE 3456 1273 < (1 + (8 / 3) * (2 / 3) ^ 1273) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3456) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3456) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3456 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1272) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1273) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1274) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1273) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1273 {s : ℕ} (hs : 3456 ≤ s) :
    epeakE s 1273 < (1 + (8 / 3) * (2 / 3) ^ 1273) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1273

theorem dc_neg_of_ge_m1273 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1273)) / 16 + G / (64 * 3 ^ 1273))
        + epeakE s 1273)
    (hs : 3456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1273

theorem threshold_m1274 : epeakE 3459 1274 < (1 + (8 / 3) * (2 / 3) ^ 1274) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3459) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3459) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3459 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1273) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1274) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1275) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1274) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1274 {s : ℕ} (hs : 3459 ≤ s) :
    epeakE s 1274 < (1 + (8 / 3) * (2 / 3) ^ 1274) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1274

theorem dc_neg_of_ge_m1274 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1274)) / 16 + G / (64 * 3 ^ 1274))
        + epeakE s 1274)
    (hs : 3459 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1274

theorem threshold_m1275 : epeakE 3462 1275 < (1 + (8 / 3) * (2 / 3) ^ 1275) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3462) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3462) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3462 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1274) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1275) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1276) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1275) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1275 {s : ℕ} (hs : 3462 ≤ s) :
    epeakE s 1275 < (1 + (8 / 3) * (2 / 3) ^ 1275) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1275

theorem dc_neg_of_ge_m1275 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1275)) / 16 + G / (64 * 3 ^ 1275))
        + epeakE s 1275)
    (hs : 3462 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1275

theorem threshold_m1276 : epeakE 3464 1276 < (1 + (8 / 3) * (2 / 3) ^ 1276) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3464) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3464) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3464 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1275) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1276) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1277) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1276) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1276 {s : ℕ} (hs : 3464 ≤ s) :
    epeakE s 1276 < (1 + (8 / 3) * (2 / 3) ^ 1276) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1276

theorem dc_neg_of_ge_m1276 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1276)) / 16 + G / (64 * 3 ^ 1276))
        + epeakE s 1276)
    (hs : 3464 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1276

theorem threshold_m1277 : epeakE 3467 1277 < (1 + (8 / 3) * (2 / 3) ^ 1277) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3467) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3467) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3467 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1276) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1277) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1278) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1277) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1277 {s : ℕ} (hs : 3467 ≤ s) :
    epeakE s 1277 < (1 + (8 / 3) * (2 / 3) ^ 1277) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1277

theorem dc_neg_of_ge_m1277 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1277)) / 16 + G / (64 * 3 ^ 1277))
        + epeakE s 1277)
    (hs : 3467 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1277

theorem threshold_m1278 : epeakE 3470 1278 < (1 + (8 / 3) * (2 / 3) ^ 1278) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3470) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3470) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3470 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1277) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1278) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1279) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1278) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1278 {s : ℕ} (hs : 3470 ≤ s) :
    epeakE s 1278 < (1 + (8 / 3) * (2 / 3) ^ 1278) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1278

theorem dc_neg_of_ge_m1278 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1278)) / 16 + G / (64 * 3 ^ 1278))
        + epeakE s 1278)
    (hs : 3470 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1278

theorem threshold_m1279 : epeakE 3472 1279 < (1 + (8 / 3) * (2 / 3) ^ 1279) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3472) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3472) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3472 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1278) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1279) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1280) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1279) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1279 {s : ℕ} (hs : 3472 ≤ s) :
    epeakE s 1279 < (1 + (8 / 3) * (2 / 3) ^ 1279) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1279

theorem dc_neg_of_ge_m1279 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1279)) / 16 + G / (64 * 3 ^ 1279))
        + epeakE s 1279)
    (hs : 3472 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1279

end CollatzConjecture.EPeakDcThresholdsExt159
