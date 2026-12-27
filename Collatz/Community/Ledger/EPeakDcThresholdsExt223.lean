import Collatz.Community.Ledger.EPeakDcThresholdsExt213

/- [lean-e] dc sign thresholds m=1784..1791 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext214-222 held unlanded at claim time, imports landed Ext213 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt223

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1784 : epeakE 4841 1784 < (1 + (8 / 3) * (2 / 3) ^ 1784) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4841) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4841) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4841 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1783) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1784) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1785) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1784) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1784 {s : ℕ} (hs : 4841 ≤ s) :
    epeakE s 1784 < (1 + (8 / 3) * (2 / 3) ^ 1784) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1784

theorem dc_neg_of_ge_m1784 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1784)) / 16 + G / (64 * 3 ^ 1784))
        + epeakE s 1784)
    (hs : 4841 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1784

theorem threshold_m1785 : epeakE 4843 1785 < (1 + (8 / 3) * (2 / 3) ^ 1785) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4843) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4843) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4843 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1784) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1785) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1786) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1785) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1785 {s : ℕ} (hs : 4843 ≤ s) :
    epeakE s 1785 < (1 + (8 / 3) * (2 / 3) ^ 1785) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1785

theorem dc_neg_of_ge_m1785 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1785)) / 16 + G / (64 * 3 ^ 1785))
        + epeakE s 1785)
    (hs : 4843 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1785

theorem threshold_m1786 : epeakE 4846 1786 < (1 + (8 / 3) * (2 / 3) ^ 1786) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4846) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4846) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4846 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1785) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1786) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1787) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1786) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1786 {s : ℕ} (hs : 4846 ≤ s) :
    epeakE s 1786 < (1 + (8 / 3) * (2 / 3) ^ 1786) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1786

theorem dc_neg_of_ge_m1786 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1786)) / 16 + G / (64 * 3 ^ 1786))
        + epeakE s 1786)
    (hs : 4846 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1786

theorem threshold_m1787 : epeakE 4849 1787 < (1 + (8 / 3) * (2 / 3) ^ 1787) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4849) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4849) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4849 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1786) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1787) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1788) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1787) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1787 {s : ℕ} (hs : 4849 ≤ s) :
    epeakE s 1787 < (1 + (8 / 3) * (2 / 3) ^ 1787) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1787

theorem dc_neg_of_ge_m1787 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1787)) / 16 + G / (64 * 3 ^ 1787))
        + epeakE s 1787)
    (hs : 4849 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1787

theorem threshold_m1788 : epeakE 4851 1788 < (1 + (8 / 3) * (2 / 3) ^ 1788) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4851) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4851) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4851 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1787) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1788) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1789) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1788) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1788 {s : ℕ} (hs : 4851 ≤ s) :
    epeakE s 1788 < (1 + (8 / 3) * (2 / 3) ^ 1788) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1788

theorem dc_neg_of_ge_m1788 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1788)) / 16 + G / (64 * 3 ^ 1788))
        + epeakE s 1788)
    (hs : 4851 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1788

theorem threshold_m1789 : epeakE 4854 1789 < (1 + (8 / 3) * (2 / 3) ^ 1789) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4854) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4854) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4854 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1788) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1789) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1790) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1789) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1789 {s : ℕ} (hs : 4854 ≤ s) :
    epeakE s 1789 < (1 + (8 / 3) * (2 / 3) ^ 1789) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1789

theorem dc_neg_of_ge_m1789 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1789)) / 16 + G / (64 * 3 ^ 1789))
        + epeakE s 1789)
    (hs : 4854 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1789

theorem threshold_m1790 : epeakE 4857 1790 < (1 + (8 / 3) * (2 / 3) ^ 1790) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4857) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4857) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4857 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1789) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1790) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1791) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1790) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1790 {s : ℕ} (hs : 4857 ≤ s) :
    epeakE s 1790 < (1 + (8 / 3) * (2 / 3) ^ 1790) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1790

theorem dc_neg_of_ge_m1790 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1790)) / 16 + G / (64 * 3 ^ 1790))
        + epeakE s 1790)
    (hs : 4857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1790

theorem threshold_m1791 : epeakE 4860 1791 < (1 + (8 / 3) * (2 / 3) ^ 1791) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4860) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4860) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4860 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1790) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1791) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1792) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1791) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1791 {s : ℕ} (hs : 4860 ≤ s) :
    epeakE s 1791 < (1 + (8 / 3) * (2 / 3) ^ 1791) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1791

theorem dc_neg_of_ge_m1791 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1791)) / 16 + G / (64 * 3 ^ 1791))
        + epeakE s 1791)
    (hs : 4860 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1791

end CollatzConjecture.EPeakDcThresholdsExt223
