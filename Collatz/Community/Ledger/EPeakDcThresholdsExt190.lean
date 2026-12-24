import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=1520..1527 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt190

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1520 : epeakE 4125 1520 < (1 + (8 / 3) * (2 / 3) ^ 1520) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4125) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4125) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4125 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1519) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1520) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1521) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1520) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1520 {s : ℕ} (hs : 4125 ≤ s) :
    epeakE s 1520 < (1 + (8 / 3) * (2 / 3) ^ 1520) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1520

theorem dc_neg_of_ge_m1520 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1520)) / 16 + G / (64 * 3 ^ 1520))
        + epeakE s 1520)
    (hs : 4125 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1520

theorem threshold_m1521 : epeakE 4128 1521 < (1 + (8 / 3) * (2 / 3) ^ 1521) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4128) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4128) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4128 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1520) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1521) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1522) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1521) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1521 {s : ℕ} (hs : 4128 ≤ s) :
    epeakE s 1521 < (1 + (8 / 3) * (2 / 3) ^ 1521) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1521

theorem dc_neg_of_ge_m1521 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1521)) / 16 + G / (64 * 3 ^ 1521))
        + epeakE s 1521)
    (hs : 4128 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1521

theorem threshold_m1522 : epeakE 4131 1522 < (1 + (8 / 3) * (2 / 3) ^ 1522) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4131) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4131) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4131 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1521) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1522) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1523) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1522) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1522 {s : ℕ} (hs : 4131 ≤ s) :
    epeakE s 1522 < (1 + (8 / 3) * (2 / 3) ^ 1522) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1522

theorem dc_neg_of_ge_m1522 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1522)) / 16 + G / (64 * 3 ^ 1522))
        + epeakE s 1522)
    (hs : 4131 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1522

theorem threshold_m1523 : epeakE 4133 1523 < (1 + (8 / 3) * (2 / 3) ^ 1523) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4133) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4133) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4133 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1522) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1523) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1524) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1523) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1523 {s : ℕ} (hs : 4133 ≤ s) :
    epeakE s 1523 < (1 + (8 / 3) * (2 / 3) ^ 1523) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1523

theorem dc_neg_of_ge_m1523 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1523)) / 16 + G / (64 * 3 ^ 1523))
        + epeakE s 1523)
    (hs : 4133 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1523

theorem threshold_m1524 : epeakE 4136 1524 < (1 + (8 / 3) * (2 / 3) ^ 1524) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4136) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4136) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4136 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1523) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1524) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1525) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1524) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1524 {s : ℕ} (hs : 4136 ≤ s) :
    epeakE s 1524 < (1 + (8 / 3) * (2 / 3) ^ 1524) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1524

theorem dc_neg_of_ge_m1524 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1524)) / 16 + G / (64 * 3 ^ 1524))
        + epeakE s 1524)
    (hs : 4136 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1524

theorem threshold_m1525 : epeakE 4139 1525 < (1 + (8 / 3) * (2 / 3) ^ 1525) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4139) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4139) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4139 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1524) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1525) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1526) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1525) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1525 {s : ℕ} (hs : 4139 ≤ s) :
    epeakE s 1525 < (1 + (8 / 3) * (2 / 3) ^ 1525) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1525

theorem dc_neg_of_ge_m1525 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1525)) / 16 + G / (64 * 3 ^ 1525))
        + epeakE s 1525)
    (hs : 4139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1525

theorem threshold_m1526 : epeakE 4142 1526 < (1 + (8 / 3) * (2 / 3) ^ 1526) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4142) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4142) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4142 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1525) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1526) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1527) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1526) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1526 {s : ℕ} (hs : 4142 ≤ s) :
    epeakE s 1526 < (1 + (8 / 3) * (2 / 3) ^ 1526) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1526

theorem dc_neg_of_ge_m1526 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1526)) / 16 + G / (64 * 3 ^ 1526))
        + epeakE s 1526)
    (hs : 4142 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1526

theorem threshold_m1527 : epeakE 4144 1527 < (1 + (8 / 3) * (2 / 3) ^ 1527) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4144) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4144) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4144 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1526) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1527) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1528) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1527) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1527 {s : ℕ} (hs : 4144 ≤ s) :
    epeakE s 1527 < (1 + (8 / 3) * (2 / 3) ^ 1527) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1527

theorem dc_neg_of_ge_m1527 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1527)) / 16 + G / (64 * 3 ^ 1527))
        + epeakE s 1527)
    (hs : 4144 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1527

end CollatzConjecture.EPeakDcThresholdsExt190
