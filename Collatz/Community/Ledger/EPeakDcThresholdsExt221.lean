import Collatz.Community.Ledger.EPeakDcThresholdsExt209

/- [lean-e] dc sign thresholds m=1768..1775 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt209; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt221

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1768 : epeakE 4797 1768 < (1 + (8 / 3) * (2 / 3) ^ 1768) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4797) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4797) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4797 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1767) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1768) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1769) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1768) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1768 {s : ℕ} (hs : 4797 ≤ s) :
    epeakE s 1768 < (1 + (8 / 3) * (2 / 3) ^ 1768) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1768

theorem dc_neg_of_ge_m1768 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1768)) / 16 + G / (64 * 3 ^ 1768))
        + epeakE s 1768)
    (hs : 4797 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1768

theorem threshold_m1769 : epeakE 4800 1769 < (1 + (8 / 3) * (2 / 3) ^ 1769) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4800) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4800) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4800 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1768) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1769) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1770) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1769) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1769 {s : ℕ} (hs : 4800 ≤ s) :
    epeakE s 1769 < (1 + (8 / 3) * (2 / 3) ^ 1769) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1769

theorem dc_neg_of_ge_m1769 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1769)) / 16 + G / (64 * 3 ^ 1769))
        + epeakE s 1769)
    (hs : 4800 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1769

theorem threshold_m1770 : epeakE 4803 1770 < (1 + (8 / 3) * (2 / 3) ^ 1770) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4803) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4803) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4803 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1769) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1770) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1771) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1770) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1770 {s : ℕ} (hs : 4803 ≤ s) :
    epeakE s 1770 < (1 + (8 / 3) * (2 / 3) ^ 1770) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1770

theorem dc_neg_of_ge_m1770 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1770)) / 16 + G / (64 * 3 ^ 1770))
        + epeakE s 1770)
    (hs : 4803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1770

theorem threshold_m1771 : epeakE 4805 1771 < (1 + (8 / 3) * (2 / 3) ^ 1771) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4805) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4805) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4805 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1770) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1771) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1772) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1771) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1771 {s : ℕ} (hs : 4805 ≤ s) :
    epeakE s 1771 < (1 + (8 / 3) * (2 / 3) ^ 1771) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1771

theorem dc_neg_of_ge_m1771 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1771)) / 16 + G / (64 * 3 ^ 1771))
        + epeakE s 1771)
    (hs : 4805 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1771

theorem threshold_m1772 : epeakE 4808 1772 < (1 + (8 / 3) * (2 / 3) ^ 1772) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4808) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4808) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4808 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1771) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1772) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1773) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1772) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1772 {s : ℕ} (hs : 4808 ≤ s) :
    epeakE s 1772 < (1 + (8 / 3) * (2 / 3) ^ 1772) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1772

theorem dc_neg_of_ge_m1772 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1772)) / 16 + G / (64 * 3 ^ 1772))
        + epeakE s 1772)
    (hs : 4808 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1772

theorem threshold_m1773 : epeakE 4811 1773 < (1 + (8 / 3) * (2 / 3) ^ 1773) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4811) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4811) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4811 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1772) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1773) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1774) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1773) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1773 {s : ℕ} (hs : 4811 ≤ s) :
    epeakE s 1773 < (1 + (8 / 3) * (2 / 3) ^ 1773) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1773

theorem dc_neg_of_ge_m1773 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1773)) / 16 + G / (64 * 3 ^ 1773))
        + epeakE s 1773)
    (hs : 4811 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1773

theorem threshold_m1774 : epeakE 4814 1774 < (1 + (8 / 3) * (2 / 3) ^ 1774) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4814) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4814) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4814 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1773) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1774) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1775) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1774) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1774 {s : ℕ} (hs : 4814 ≤ s) :
    epeakE s 1774 < (1 + (8 / 3) * (2 / 3) ^ 1774) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1774

theorem dc_neg_of_ge_m1774 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1774)) / 16 + G / (64 * 3 ^ 1774))
        + epeakE s 1774)
    (hs : 4814 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1774

theorem threshold_m1775 : epeakE 4816 1775 < (1 + (8 / 3) * (2 / 3) ^ 1775) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4816) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4816) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4816 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1774) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1775) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1776) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1775) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1775 {s : ℕ} (hs : 4816 ≤ s) :
    epeakE s 1775 < (1 + (8 / 3) * (2 / 3) ^ 1775) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1775

theorem dc_neg_of_ge_m1775 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1775)) / 16 + G / (64 * 3 ^ 1775))
        + epeakE s 1775)
    (hs : 4816 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1775

end CollatzConjecture.EPeakDcThresholdsExt221
