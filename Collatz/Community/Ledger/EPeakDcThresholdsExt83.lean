import Collatz.Community.Ledger.EPeakDcThresholdsExt81
/- [lean-e] dc sign thresholds m=664..671 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext81
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt83

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m664 : epeakE 1806 664 < (1 + (8 / 3) * (2 / 3) ^ 664) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1806) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1806) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1806 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 663) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 664) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 665) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 664) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m664 {s : ℕ} (hs : 1806 ≤ s) :
    epeakE s 664 < (1 + (8 / 3) * (2 / 3) ^ 664) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m664

theorem dc_neg_of_ge_m664 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 664)) / 16 + G / (64 * 3 ^ 664))
        + epeakE s 664)
    (hs : 1806 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m664

theorem threshold_m665 : epeakE 1809 665 < (1 + (8 / 3) * (2 / 3) ^ 665) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1809) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1809) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1809 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 664) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 665) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 666) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 665) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m665 {s : ℕ} (hs : 1809 ≤ s) :
    epeakE s 665 < (1 + (8 / 3) * (2 / 3) ^ 665) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m665

theorem dc_neg_of_ge_m665 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 665)) / 16 + G / (64 * 3 ^ 665))
        + epeakE s 665)
    (hs : 1809 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m665

theorem threshold_m666 : epeakE 1811 666 < (1 + (8 / 3) * (2 / 3) ^ 666) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1811) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1811) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1811 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 665) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 666) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 667) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 666) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m666 {s : ℕ} (hs : 1811 ≤ s) :
    epeakE s 666 < (1 + (8 / 3) * (2 / 3) ^ 666) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m666

theorem dc_neg_of_ge_m666 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 666)) / 16 + G / (64 * 3 ^ 666))
        + epeakE s 666)
    (hs : 1811 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m666

theorem threshold_m667 : epeakE 1814 667 < (1 + (8 / 3) * (2 / 3) ^ 667) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1814) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1814) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1814 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 666) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 667) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 668) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 667) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m667 {s : ℕ} (hs : 1814 ≤ s) :
    epeakE s 667 < (1 + (8 / 3) * (2 / 3) ^ 667) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m667

theorem dc_neg_of_ge_m667 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 667)) / 16 + G / (64 * 3 ^ 667))
        + epeakE s 667)
    (hs : 1814 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m667

theorem threshold_m668 : epeakE 1817 668 < (1 + (8 / 3) * (2 / 3) ^ 668) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1817) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1817) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1817 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 667) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 668) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 669) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 668) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m668 {s : ℕ} (hs : 1817 ≤ s) :
    epeakE s 668 < (1 + (8 / 3) * (2 / 3) ^ 668) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m668

theorem dc_neg_of_ge_m668 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 668)) / 16 + G / (64 * 3 ^ 668))
        + epeakE s 668)
    (hs : 1817 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m668

theorem threshold_m669 : epeakE 1820 669 < (1 + (8 / 3) * (2 / 3) ^ 669) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1820) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1820) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1820 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 668) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 669) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 670) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 669) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m669 {s : ℕ} (hs : 1820 ≤ s) :
    epeakE s 669 < (1 + (8 / 3) * (2 / 3) ^ 669) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m669

theorem dc_neg_of_ge_m669 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 669)) / 16 + G / (64 * 3 ^ 669))
        + epeakE s 669)
    (hs : 1820 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m669

theorem threshold_m670 : epeakE 1822 670 < (1 + (8 / 3) * (2 / 3) ^ 670) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1822) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1822) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1822 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 669) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 670) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 671) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 670) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m670 {s : ℕ} (hs : 1822 ≤ s) :
    epeakE s 670 < (1 + (8 / 3) * (2 / 3) ^ 670) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m670

theorem dc_neg_of_ge_m670 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 670)) / 16 + G / (64 * 3 ^ 670))
        + epeakE s 670)
    (hs : 1822 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m670

theorem threshold_m671 : epeakE 1825 671 < (1 + (8 / 3) * (2 / 3) ^ 671) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1825) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1825) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1825 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 670) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 671) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 672) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 671) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m671 {s : ℕ} (hs : 1825 ≤ s) :
    epeakE s 671 < (1 + (8 / 3) * (2 / 3) ^ 671) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m671

theorem dc_neg_of_ge_m671 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 671)) / 16 + G / (64 * 3 ^ 671))
        + epeakE s 671)
    (hs : 1825 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m671

end CollatzConjecture.EPeakDcThresholdsExt83
