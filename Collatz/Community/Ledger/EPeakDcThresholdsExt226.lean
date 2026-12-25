import Collatz.Community.Ledger.EPeakDcThresholdsExt217

/- [lean-e] dc sign thresholds m=1808..1815 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt217; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt226

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1808 : epeakE 4906 1808 < (1 + (8 / 3) * (2 / 3) ^ 1808) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4906) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4906) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4906 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1807) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1808) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1809) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1808) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1808 {s : ℕ} (hs : 4906 ≤ s) :
    epeakE s 1808 < (1 + (8 / 3) * (2 / 3) ^ 1808) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1808

theorem dc_neg_of_ge_m1808 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1808)) / 16 + G / (64 * 3 ^ 1808))
        + epeakE s 1808)
    (hs : 4906 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1808

theorem threshold_m1809 : epeakE 4908 1809 < (1 + (8 / 3) * (2 / 3) ^ 1809) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4908) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4908) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4908 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1808) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1809) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1810) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1809) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1809 {s : ℕ} (hs : 4908 ≤ s) :
    epeakE s 1809 < (1 + (8 / 3) * (2 / 3) ^ 1809) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1809

theorem dc_neg_of_ge_m1809 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1809)) / 16 + G / (64 * 3 ^ 1809))
        + epeakE s 1809)
    (hs : 4908 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1809

theorem threshold_m1810 : epeakE 4911 1810 < (1 + (8 / 3) * (2 / 3) ^ 1810) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4911) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4911) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4911 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1809) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1810) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1811) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1810) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1810 {s : ℕ} (hs : 4911 ≤ s) :
    epeakE s 1810 < (1 + (8 / 3) * (2 / 3) ^ 1810) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1810

theorem dc_neg_of_ge_m1810 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1810)) / 16 + G / (64 * 3 ^ 1810))
        + epeakE s 1810)
    (hs : 4911 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1810

theorem threshold_m1811 : epeakE 4914 1811 < (1 + (8 / 3) * (2 / 3) ^ 1811) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4914) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4914) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4914 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1810) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1811) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1812) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1811) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1811 {s : ℕ} (hs : 4914 ≤ s) :
    epeakE s 1811 < (1 + (8 / 3) * (2 / 3) ^ 1811) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1811

theorem dc_neg_of_ge_m1811 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1811)) / 16 + G / (64 * 3 ^ 1811))
        + epeakE s 1811)
    (hs : 4914 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1811

theorem threshold_m1812 : epeakE 4917 1812 < (1 + (8 / 3) * (2 / 3) ^ 1812) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4917) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4917) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4917 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1811) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1812) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1813) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1812) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1812 {s : ℕ} (hs : 4917 ≤ s) :
    epeakE s 1812 < (1 + (8 / 3) * (2 / 3) ^ 1812) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1812

theorem dc_neg_of_ge_m1812 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1812)) / 16 + G / (64 * 3 ^ 1812))
        + epeakE s 1812)
    (hs : 4917 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1812

theorem threshold_m1813 : epeakE 4919 1813 < (1 + (8 / 3) * (2 / 3) ^ 1813) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4919) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4919) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4919 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1812) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1813) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1814) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1813) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1813 {s : ℕ} (hs : 4919 ≤ s) :
    epeakE s 1813 < (1 + (8 / 3) * (2 / 3) ^ 1813) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1813

theorem dc_neg_of_ge_m1813 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1813)) / 16 + G / (64 * 3 ^ 1813))
        + epeakE s 1813)
    (hs : 4919 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1813

theorem threshold_m1814 : epeakE 4922 1814 < (1 + (8 / 3) * (2 / 3) ^ 1814) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4922) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4922) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4922 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1813) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1814) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1815) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1814) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1814 {s : ℕ} (hs : 4922 ≤ s) :
    epeakE s 1814 < (1 + (8 / 3) * (2 / 3) ^ 1814) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1814

theorem dc_neg_of_ge_m1814 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1814)) / 16 + G / (64 * 3 ^ 1814))
        + epeakE s 1814)
    (hs : 4922 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1814

theorem threshold_m1815 : epeakE 4925 1815 < (1 + (8 / 3) * (2 / 3) ^ 1815) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4925) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4925) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4925 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1814) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1815) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1816) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1815) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1815 {s : ℕ} (hs : 4925 ≤ s) :
    epeakE s 1815 < (1 + (8 / 3) * (2 / 3) ^ 1815) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1815

theorem dc_neg_of_ge_m1815 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1815)) / 16 + G / (64 * 3 ^ 1815))
        + epeakE s 1815)
    (hs : 4925 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1815

end CollatzConjecture.EPeakDcThresholdsExt226
