import Collatz.Community.Ledger.EPeakDcThresholdsExt211

/- [lean-e] dc sign thresholds m=1752..1759 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt219

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1752 : epeakE 4754 1752 < (1 + (8 / 3) * (2 / 3) ^ 1752) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4754) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4754) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4754 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1751) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1752) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1753) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1752) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1752 {s : ℕ} (hs : 4754 ≤ s) :
    epeakE s 1752 < (1 + (8 / 3) * (2 / 3) ^ 1752) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1752

theorem dc_neg_of_ge_m1752 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1752)) / 16 + G / (64 * 3 ^ 1752))
        + epeakE s 1752)
    (hs : 4754 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1752

theorem threshold_m1753 : epeakE 4757 1753 < (1 + (8 / 3) * (2 / 3) ^ 1753) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4757) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4757) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4757 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1752) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1753) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1754) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1753) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1753 {s : ℕ} (hs : 4757 ≤ s) :
    epeakE s 1753 < (1 + (8 / 3) * (2 / 3) ^ 1753) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1753

theorem dc_neg_of_ge_m1753 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1753)) / 16 + G / (64 * 3 ^ 1753))
        + epeakE s 1753)
    (hs : 4757 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1753

theorem threshold_m1754 : epeakE 4759 1754 < (1 + (8 / 3) * (2 / 3) ^ 1754) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4759) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4759) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4759 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1753) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1754) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1755) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1754) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1754 {s : ℕ} (hs : 4759 ≤ s) :
    epeakE s 1754 < (1 + (8 / 3) * (2 / 3) ^ 1754) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1754

theorem dc_neg_of_ge_m1754 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1754)) / 16 + G / (64 * 3 ^ 1754))
        + epeakE s 1754)
    (hs : 4759 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1754

theorem threshold_m1755 : epeakE 4762 1755 < (1 + (8 / 3) * (2 / 3) ^ 1755) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4762) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4762) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4762 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1754) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1755) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1756) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1755) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1755 {s : ℕ} (hs : 4762 ≤ s) :
    epeakE s 1755 < (1 + (8 / 3) * (2 / 3) ^ 1755) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1755

theorem dc_neg_of_ge_m1755 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1755)) / 16 + G / (64 * 3 ^ 1755))
        + epeakE s 1755)
    (hs : 4762 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1755

theorem threshold_m1756 : epeakE 4765 1756 < (1 + (8 / 3) * (2 / 3) ^ 1756) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4765) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4765) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4765 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1755) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1756) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1757) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1756) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1756 {s : ℕ} (hs : 4765 ≤ s) :
    epeakE s 1756 < (1 + (8 / 3) * (2 / 3) ^ 1756) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1756

theorem dc_neg_of_ge_m1756 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1756)) / 16 + G / (64 * 3 ^ 1756))
        + epeakE s 1756)
    (hs : 4765 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1756

theorem threshold_m1757 : epeakE 4767 1757 < (1 + (8 / 3) * (2 / 3) ^ 1757) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4767) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4767) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4767 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1756) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1757) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1758) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1757) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1757 {s : ℕ} (hs : 4767 ≤ s) :
    epeakE s 1757 < (1 + (8 / 3) * (2 / 3) ^ 1757) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1757

theorem dc_neg_of_ge_m1757 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1757)) / 16 + G / (64 * 3 ^ 1757))
        + epeakE s 1757)
    (hs : 4767 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1757

theorem threshold_m1758 : epeakE 4770 1758 < (1 + (8 / 3) * (2 / 3) ^ 1758) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4770) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4770) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4770 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1757) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1758) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1759) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1758) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1758 {s : ℕ} (hs : 4770 ≤ s) :
    epeakE s 1758 < (1 + (8 / 3) * (2 / 3) ^ 1758) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1758

theorem dc_neg_of_ge_m1758 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1758)) / 16 + G / (64 * 3 ^ 1758))
        + epeakE s 1758)
    (hs : 4770 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1758

theorem threshold_m1759 : epeakE 4773 1759 < (1 + (8 / 3) * (2 / 3) ^ 1759) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4773) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4773) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4773 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1758) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1759) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1760) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1759) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1759 {s : ℕ} (hs : 4773 ≤ s) :
    epeakE s 1759 < (1 + (8 / 3) * (2 / 3) ^ 1759) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1759

theorem dc_neg_of_ge_m1759 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1759)) / 16 + G / (64 * 3 ^ 1759))
        + epeakE s 1759)
    (hs : 4773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1759

end CollatzConjecture.EPeakDcThresholdsExt219
