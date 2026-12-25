import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=1728..1735 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt216

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1728 : epeakE 4689 1728 < (1 + (8 / 3) * (2 / 3) ^ 1728) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4689) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4689) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4689 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1727) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1728) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1729) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1728) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1728 {s : ℕ} (hs : 4689 ≤ s) :
    epeakE s 1728 < (1 + (8 / 3) * (2 / 3) ^ 1728) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1728

theorem dc_neg_of_ge_m1728 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1728)) / 16 + G / (64 * 3 ^ 1728))
        + epeakE s 1728)
    (hs : 4689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1728

theorem threshold_m1729 : epeakE 4692 1729 < (1 + (8 / 3) * (2 / 3) ^ 1729) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4692) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4692) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4692 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1728) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1729) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1730) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1729) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1729 {s : ℕ} (hs : 4692 ≤ s) :
    epeakE s 1729 < (1 + (8 / 3) * (2 / 3) ^ 1729) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1729

theorem dc_neg_of_ge_m1729 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1729)) / 16 + G / (64 * 3 ^ 1729))
        + epeakE s 1729)
    (hs : 4692 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1729

theorem threshold_m1730 : epeakE 4694 1730 < (1 + (8 / 3) * (2 / 3) ^ 1730) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4694) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4694) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4694 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1729) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1730) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1731) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1730) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1730 {s : ℕ} (hs : 4694 ≤ s) :
    epeakE s 1730 < (1 + (8 / 3) * (2 / 3) ^ 1730) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1730

theorem dc_neg_of_ge_m1730 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1730)) / 16 + G / (64 * 3 ^ 1730))
        + epeakE s 1730)
    (hs : 4694 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1730

theorem threshold_m1731 : epeakE 4697 1731 < (1 + (8 / 3) * (2 / 3) ^ 1731) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4697) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4697) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4697 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1730) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1731) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1732) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1731) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1731 {s : ℕ} (hs : 4697 ≤ s) :
    epeakE s 1731 < (1 + (8 / 3) * (2 / 3) ^ 1731) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1731

theorem dc_neg_of_ge_m1731 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1731)) / 16 + G / (64 * 3 ^ 1731))
        + epeakE s 1731)
    (hs : 4697 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1731

theorem threshold_m1732 : epeakE 4700 1732 < (1 + (8 / 3) * (2 / 3) ^ 1732) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4700) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4700) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4700 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1731) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1732) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1733) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1732) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1732 {s : ℕ} (hs : 4700 ≤ s) :
    epeakE s 1732 < (1 + (8 / 3) * (2 / 3) ^ 1732) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1732

theorem dc_neg_of_ge_m1732 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1732)) / 16 + G / (64 * 3 ^ 1732))
        + epeakE s 1732)
    (hs : 4700 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1732

theorem threshold_m1733 : epeakE 4702 1733 < (1 + (8 / 3) * (2 / 3) ^ 1733) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4702) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4702) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4702 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1732) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1733) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1734) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1733) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1733 {s : ℕ} (hs : 4702 ≤ s) :
    epeakE s 1733 < (1 + (8 / 3) * (2 / 3) ^ 1733) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1733

theorem dc_neg_of_ge_m1733 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1733)) / 16 + G / (64 * 3 ^ 1733))
        + epeakE s 1733)
    (hs : 4702 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1733

theorem threshold_m1734 : epeakE 4705 1734 < (1 + (8 / 3) * (2 / 3) ^ 1734) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4705) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4705) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4705 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1733) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1734) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1735) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1734) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1734 {s : ℕ} (hs : 4705 ≤ s) :
    epeakE s 1734 < (1 + (8 / 3) * (2 / 3) ^ 1734) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1734

theorem dc_neg_of_ge_m1734 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1734)) / 16 + G / (64 * 3 ^ 1734))
        + epeakE s 1734)
    (hs : 4705 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1734

theorem threshold_m1735 : epeakE 4708 1735 < (1 + (8 / 3) * (2 / 3) ^ 1735) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4708) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4708) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4708 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1734) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1735) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1736) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1735) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1735 {s : ℕ} (hs : 4708 ≤ s) :
    epeakE s 1735 < (1 + (8 / 3) * (2 / 3) ^ 1735) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1735

theorem dc_neg_of_ge_m1735 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1735)) / 16 + G / (64 * 3 ^ 1735))
        + epeakE s 1735)
    (hs : 4708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1735

end CollatzConjecture.EPeakDcThresholdsExt216
