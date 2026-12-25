import Collatz.Community.Ledger.EPeakDcThresholdsExt161

/- [lean-e] dc sign thresholds m=1344..1351 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext163-167 held unlanded at claim time, imports landed Ext161 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt168

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1344 : epeakE 3648 1344 < (1 + (8 / 3) * (2 / 3) ^ 1344) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3648) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3648) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3648 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1343) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1344) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1345) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1344) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1344 {s : ℕ} (hs : 3648 ≤ s) :
    epeakE s 1344 < (1 + (8 / 3) * (2 / 3) ^ 1344) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1344

theorem dc_neg_of_ge_m1344 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1344)) / 16 + G / (64 * 3 ^ 1344))
        + epeakE s 1344)
    (hs : 3648 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1344

theorem threshold_m1345 : epeakE 3651 1345 < (1 + (8 / 3) * (2 / 3) ^ 1345) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3651) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3651) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3651 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1344) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1345) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1346) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1345) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1345 {s : ℕ} (hs : 3651 ≤ s) :
    epeakE s 1345 < (1 + (8 / 3) * (2 / 3) ^ 1345) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1345

theorem dc_neg_of_ge_m1345 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1345)) / 16 + G / (64 * 3 ^ 1345))
        + epeakE s 1345)
    (hs : 3651 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1345

theorem threshold_m1346 : epeakE 3654 1346 < (1 + (8 / 3) * (2 / 3) ^ 1346) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3654) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3654) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3654 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1345) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1346) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1347) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1346) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1346 {s : ℕ} (hs : 3654 ≤ s) :
    epeakE s 1346 < (1 + (8 / 3) * (2 / 3) ^ 1346) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1346

theorem dc_neg_of_ge_m1346 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1346)) / 16 + G / (64 * 3 ^ 1346))
        + epeakE s 1346)
    (hs : 3654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1346

theorem threshold_m1347 : epeakE 3657 1347 < (1 + (8 / 3) * (2 / 3) ^ 1347) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3657) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3657) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3657 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1346) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1347) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1348) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1347) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1347 {s : ℕ} (hs : 3657 ≤ s) :
    epeakE s 1347 < (1 + (8 / 3) * (2 / 3) ^ 1347) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1347

theorem dc_neg_of_ge_m1347 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1347)) / 16 + G / (64 * 3 ^ 1347))
        + epeakE s 1347)
    (hs : 3657 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1347

theorem threshold_m1348 : epeakE 3659 1348 < (1 + (8 / 3) * (2 / 3) ^ 1348) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3659) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3659) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3659 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1347) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1348) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1349) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1348) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1348 {s : ℕ} (hs : 3659 ≤ s) :
    epeakE s 1348 < (1 + (8 / 3) * (2 / 3) ^ 1348) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1348

theorem dc_neg_of_ge_m1348 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1348)) / 16 + G / (64 * 3 ^ 1348))
        + epeakE s 1348)
    (hs : 3659 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1348

theorem threshold_m1349 : epeakE 3662 1349 < (1 + (8 / 3) * (2 / 3) ^ 1349) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3662) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3662) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3662 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1348) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1349) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1350) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1349) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1349 {s : ℕ} (hs : 3662 ≤ s) :
    epeakE s 1349 < (1 + (8 / 3) * (2 / 3) ^ 1349) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1349

theorem dc_neg_of_ge_m1349 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1349)) / 16 + G / (64 * 3 ^ 1349))
        + epeakE s 1349)
    (hs : 3662 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1349

theorem threshold_m1350 : epeakE 3665 1350 < (1 + (8 / 3) * (2 / 3) ^ 1350) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3665) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3665) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3665 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1349) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1350) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1351) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1350) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1350 {s : ℕ} (hs : 3665 ≤ s) :
    epeakE s 1350 < (1 + (8 / 3) * (2 / 3) ^ 1350) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1350

theorem dc_neg_of_ge_m1350 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1350)) / 16 + G / (64 * 3 ^ 1350))
        + epeakE s 1350)
    (hs : 3665 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1350

theorem threshold_m1351 : epeakE 3667 1351 < (1 + (8 / 3) * (2 / 3) ^ 1351) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3667) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3667) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3667 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1350) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1351) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1352) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1351) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1351 {s : ℕ} (hs : 3667 ≤ s) :
    epeakE s 1351 < (1 + (8 / 3) * (2 / 3) ^ 1351) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1351

theorem dc_neg_of_ge_m1351 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1351)) / 16 + G / (64 * 3 ^ 1351))
        + epeakE s 1351)
    (hs : 3667 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1351

end CollatzConjecture.EPeakDcThresholdsExt168
