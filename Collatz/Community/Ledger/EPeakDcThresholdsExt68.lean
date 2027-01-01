import Collatz.Community.Ledger.EPeakDcThresholdsExt67

/- [lean-e] dc sign thresholds m=544..551 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed Ext67; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt68

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m544 : epeakE 1481 544 < (1 + (8 / 3) * (2 / 3) ^ 544) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1481) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1481) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1481 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 543) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 544) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 545) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 544) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m544 {s : ℕ} (hs : 1481 ≤ s) :
    epeakE s 544 < (1 + (8 / 3) * (2 / 3) ^ 544) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m544

theorem dc_neg_of_ge_m544 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 544)) / 16 + G / (64 * 3 ^ 544))
        + epeakE s 544)
    (hs : 1481 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m544

theorem threshold_m545 : epeakE 1484 545 < (1 + (8 / 3) * (2 / 3) ^ 545) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1484) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1484) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1484 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 544) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 545) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 546) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 545) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m545 {s : ℕ} (hs : 1484 ≤ s) :
    epeakE s 545 < (1 + (8 / 3) * (2 / 3) ^ 545) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m545

theorem dc_neg_of_ge_m545 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 545)) / 16 + G / (64 * 3 ^ 545))
        + epeakE s 545)
    (hs : 1484 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m545

theorem threshold_m546 : epeakE 1486 546 < (1 + (8 / 3) * (2 / 3) ^ 546) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1486) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1486) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1486 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 545) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 546) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 547) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 546) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m546 {s : ℕ} (hs : 1486 ≤ s) :
    epeakE s 546 < (1 + (8 / 3) * (2 / 3) ^ 546) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m546

theorem dc_neg_of_ge_m546 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 546)) / 16 + G / (64 * 3 ^ 546))
        + epeakE s 546)
    (hs : 1486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m546

theorem threshold_m547 : epeakE 1489 547 < (1 + (8 / 3) * (2 / 3) ^ 547) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1489) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1489) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1489 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 546) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 547) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 548) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 547) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m547 {s : ℕ} (hs : 1489 ≤ s) :
    epeakE s 547 < (1 + (8 / 3) * (2 / 3) ^ 547) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m547

theorem dc_neg_of_ge_m547 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 547)) / 16 + G / (64 * 3 ^ 547))
        + epeakE s 547)
    (hs : 1489 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m547

theorem threshold_m548 : epeakE 1492 548 < (1 + (8 / 3) * (2 / 3) ^ 548) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1492) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1492) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1492 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 547) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 548) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 549) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 548) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m548 {s : ℕ} (hs : 1492 ≤ s) :
    epeakE s 548 < (1 + (8 / 3) * (2 / 3) ^ 548) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m548

theorem dc_neg_of_ge_m548 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 548)) / 16 + G / (64 * 3 ^ 548))
        + epeakE s 548)
    (hs : 1492 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m548

theorem threshold_m549 : epeakE 1494 549 < (1 + (8 / 3) * (2 / 3) ^ 549) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1494) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1494) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1494 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 548) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 549) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 550) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 549) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m549 {s : ℕ} (hs : 1494 ≤ s) :
    epeakE s 549 < (1 + (8 / 3) * (2 / 3) ^ 549) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m549

theorem dc_neg_of_ge_m549 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 549)) / 16 + G / (64 * 3 ^ 549))
        + epeakE s 549)
    (hs : 1494 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m549

theorem threshold_m550 : epeakE 1497 550 < (1 + (8 / 3) * (2 / 3) ^ 550) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1497) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1497) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1497 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 549) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 550) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 551) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 550) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m550 {s : ℕ} (hs : 1497 ≤ s) :
    epeakE s 550 < (1 + (8 / 3) * (2 / 3) ^ 550) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m550

theorem dc_neg_of_ge_m550 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 550)) / 16 + G / (64 * 3 ^ 550))
        + epeakE s 550)
    (hs : 1497 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m550

theorem threshold_m551 : epeakE 1500 551 < (1 + (8 / 3) * (2 / 3) ^ 551) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1500) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1500) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1500 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 550) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 551) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 552) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 551) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m551 {s : ℕ} (hs : 1500 ≤ s) :
    epeakE s 551 < (1 + (8 / 3) * (2 / 3) ^ 551) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m551

theorem dc_neg_of_ge_m551 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 551)) / 16 + G / (64 * 3 ^ 551))
        + epeakE s 551)
    (hs : 1500 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m551

end CollatzConjecture.EPeakDcThresholdsExt68
