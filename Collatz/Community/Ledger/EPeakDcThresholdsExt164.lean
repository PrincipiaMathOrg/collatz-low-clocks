import Collatz.Community.Ledger.EPeakDcThresholdsExt156

/- [lean-e] dc sign thresholds m=1312..1319 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt164

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1312 : epeakE 3562 1312 < (1 + (8 / 3) * (2 / 3) ^ 1312) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3562) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3562) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3562 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1311) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1312) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1313) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1312) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1312 {s : ℕ} (hs : 3562 ≤ s) :
    epeakE s 1312 < (1 + (8 / 3) * (2 / 3) ^ 1312) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1312

theorem dc_neg_of_ge_m1312 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1312)) / 16 + G / (64 * 3 ^ 1312))
        + epeakE s 1312)
    (hs : 3562 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1312

theorem threshold_m1313 : epeakE 3564 1313 < (1 + (8 / 3) * (2 / 3) ^ 1313) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3564) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3564) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3564 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1312) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1313) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1314) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1313) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1313 {s : ℕ} (hs : 3564 ≤ s) :
    epeakE s 1313 < (1 + (8 / 3) * (2 / 3) ^ 1313) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1313

theorem dc_neg_of_ge_m1313 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1313)) / 16 + G / (64 * 3 ^ 1313))
        + epeakE s 1313)
    (hs : 3564 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1313

theorem threshold_m1314 : epeakE 3567 1314 < (1 + (8 / 3) * (2 / 3) ^ 1314) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3567) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3567) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3567 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1313) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1314) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1315) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1314) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1314 {s : ℕ} (hs : 3567 ≤ s) :
    epeakE s 1314 < (1 + (8 / 3) * (2 / 3) ^ 1314) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1314

theorem dc_neg_of_ge_m1314 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1314)) / 16 + G / (64 * 3 ^ 1314))
        + epeakE s 1314)
    (hs : 3567 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1314

theorem threshold_m1315 : epeakE 3570 1315 < (1 + (8 / 3) * (2 / 3) ^ 1315) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3570) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3570) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3570 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1314) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1315) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1316) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1315) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1315 {s : ℕ} (hs : 3570 ≤ s) :
    epeakE s 1315 < (1 + (8 / 3) * (2 / 3) ^ 1315) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1315

theorem dc_neg_of_ge_m1315 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1315)) / 16 + G / (64 * 3 ^ 1315))
        + epeakE s 1315)
    (hs : 3570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1315

theorem threshold_m1316 : epeakE 3573 1316 < (1 + (8 / 3) * (2 / 3) ^ 1316) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3573) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3573) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3573 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1315) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1316) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1317) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1316) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1316 {s : ℕ} (hs : 3573 ≤ s) :
    epeakE s 1316 < (1 + (8 / 3) * (2 / 3) ^ 1316) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1316

theorem dc_neg_of_ge_m1316 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1316)) / 16 + G / (64 * 3 ^ 1316))
        + epeakE s 1316)
    (hs : 3573 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1316

theorem threshold_m1317 : epeakE 3575 1317 < (1 + (8 / 3) * (2 / 3) ^ 1317) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3575) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3575) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3575 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1316) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1317) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1318) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1317) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1317 {s : ℕ} (hs : 3575 ≤ s) :
    epeakE s 1317 < (1 + (8 / 3) * (2 / 3) ^ 1317) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1317

theorem dc_neg_of_ge_m1317 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1317)) / 16 + G / (64 * 3 ^ 1317))
        + epeakE s 1317)
    (hs : 3575 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1317

theorem threshold_m1318 : epeakE 3578 1318 < (1 + (8 / 3) * (2 / 3) ^ 1318) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3578) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3578) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3578 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1317) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1318) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1319) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1318) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1318 {s : ℕ} (hs : 3578 ≤ s) :
    epeakE s 1318 < (1 + (8 / 3) * (2 / 3) ^ 1318) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1318

theorem dc_neg_of_ge_m1318 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1318)) / 16 + G / (64 * 3 ^ 1318))
        + epeakE s 1318)
    (hs : 3578 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1318

theorem threshold_m1319 : epeakE 3581 1319 < (1 + (8 / 3) * (2 / 3) ^ 1319) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3581) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3581) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3581 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1318) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1319) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1320) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1319) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1319 {s : ℕ} (hs : 3581 ≤ s) :
    epeakE s 1319 < (1 + (8 / 3) * (2 / 3) ^ 1319) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1319

theorem dc_neg_of_ge_m1319 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1319)) / 16 + G / (64 * 3 ^ 1319))
        + epeakE s 1319)
    (hs : 3581 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1319

end CollatzConjecture.EPeakDcThresholdsExt164
