import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=1360..1367 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt170

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1360 : epeakE 3692 1360 < (1 + (8 / 3) * (2 / 3) ^ 1360) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3692) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3692) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3692 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1359) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1360) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1361) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1360) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1360 {s : ℕ} (hs : 3692 ≤ s) :
    epeakE s 1360 < (1 + (8 / 3) * (2 / 3) ^ 1360) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1360

theorem dc_neg_of_ge_m1360 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1360)) / 16 + G / (64 * 3 ^ 1360))
        + epeakE s 1360)
    (hs : 3692 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1360

theorem threshold_m1361 : epeakE 3695 1361 < (1 + (8 / 3) * (2 / 3) ^ 1361) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3695) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3695) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3695 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1360) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1361) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1362) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1361) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1361 {s : ℕ} (hs : 3695 ≤ s) :
    epeakE s 1361 < (1 + (8 / 3) * (2 / 3) ^ 1361) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1361

theorem dc_neg_of_ge_m1361 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1361)) / 16 + G / (64 * 3 ^ 1361))
        + epeakE s 1361)
    (hs : 3695 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1361

theorem threshold_m1362 : epeakE 3697 1362 < (1 + (8 / 3) * (2 / 3) ^ 1362) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3697) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3697) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3697 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1361) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1362) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1363) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1362) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1362 {s : ℕ} (hs : 3697 ≤ s) :
    epeakE s 1362 < (1 + (8 / 3) * (2 / 3) ^ 1362) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1362

theorem dc_neg_of_ge_m1362 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1362)) / 16 + G / (64 * 3 ^ 1362))
        + epeakE s 1362)
    (hs : 3697 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1362

theorem threshold_m1363 : epeakE 3700 1363 < (1 + (8 / 3) * (2 / 3) ^ 1363) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3700) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3700) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3700 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1362) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1363) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1364) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1363) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1363 {s : ℕ} (hs : 3700 ≤ s) :
    epeakE s 1363 < (1 + (8 / 3) * (2 / 3) ^ 1363) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1363

theorem dc_neg_of_ge_m1363 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1363)) / 16 + G / (64 * 3 ^ 1363))
        + epeakE s 1363)
    (hs : 3700 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1363

theorem threshold_m1364 : epeakE 3703 1364 < (1 + (8 / 3) * (2 / 3) ^ 1364) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3703) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3703) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3703 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1363) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1364) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1365) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1364) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1364 {s : ℕ} (hs : 3703 ≤ s) :
    epeakE s 1364 < (1 + (8 / 3) * (2 / 3) ^ 1364) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1364

theorem dc_neg_of_ge_m1364 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1364)) / 16 + G / (64 * 3 ^ 1364))
        + epeakE s 1364)
    (hs : 3703 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1364

theorem threshold_m1365 : epeakE 3705 1365 < (1 + (8 / 3) * (2 / 3) ^ 1365) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3705) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3705) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3705 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1364) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1365) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1366) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1365) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1365 {s : ℕ} (hs : 3705 ≤ s) :
    epeakE s 1365 < (1 + (8 / 3) * (2 / 3) ^ 1365) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1365

theorem dc_neg_of_ge_m1365 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1365)) / 16 + G / (64 * 3 ^ 1365))
        + epeakE s 1365)
    (hs : 3705 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1365

theorem threshold_m1366 : epeakE 3708 1366 < (1 + (8 / 3) * (2 / 3) ^ 1366) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3708) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3708) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3708 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1365) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1366) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1367) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1366) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1366 {s : ℕ} (hs : 3708 ≤ s) :
    epeakE s 1366 < (1 + (8 / 3) * (2 / 3) ^ 1366) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1366

theorem dc_neg_of_ge_m1366 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1366)) / 16 + G / (64 * 3 ^ 1366))
        + epeakE s 1366)
    (hs : 3708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1366

theorem threshold_m1367 : epeakE 3711 1367 < (1 + (8 / 3) * (2 / 3) ^ 1367) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3711) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3711) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3711 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1366) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1367) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1368) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1367) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1367 {s : ℕ} (hs : 3711 ≤ s) :
    epeakE s 1367 < (1 + (8 / 3) * (2 / 3) ^ 1367) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1367

theorem dc_neg_of_ge_m1367 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1367)) / 16 + G / (64 * 3 ^ 1367))
        + epeakE s 1367)
    (hs : 3711 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1367

end CollatzConjecture.EPeakDcThresholdsExt170
