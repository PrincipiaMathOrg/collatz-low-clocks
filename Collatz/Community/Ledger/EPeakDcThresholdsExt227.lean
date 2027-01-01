import Collatz.Community.Ledger.EPeakDcThresholdsExt219

/- [lean-e] dc sign thresholds m=1816..1823 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt227

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1816 : epeakE 4927 1816 < (1 + (8 / 3) * (2 / 3) ^ 1816) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4927) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4927) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4927 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1815) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1816) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1817) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1816) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1816 {s : ℕ} (hs : 4927 ≤ s) :
    epeakE s 1816 < (1 + (8 / 3) * (2 / 3) ^ 1816) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1816

theorem dc_neg_of_ge_m1816 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1816)) / 16 + G / (64 * 3 ^ 1816))
        + epeakE s 1816)
    (hs : 4927 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1816

theorem threshold_m1817 : epeakE 4930 1817 < (1 + (8 / 3) * (2 / 3) ^ 1817) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4930) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4930) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4930 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1816) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1817) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1818) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1817) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1817 {s : ℕ} (hs : 4930 ≤ s) :
    epeakE s 1817 < (1 + (8 / 3) * (2 / 3) ^ 1817) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1817

theorem dc_neg_of_ge_m1817 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1817)) / 16 + G / (64 * 3 ^ 1817))
        + epeakE s 1817)
    (hs : 4930 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1817

theorem threshold_m1818 : epeakE 4933 1818 < (1 + (8 / 3) * (2 / 3) ^ 1818) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4933) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4933) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4933 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1817) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1818) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1819) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1818) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1818 {s : ℕ} (hs : 4933 ≤ s) :
    epeakE s 1818 < (1 + (8 / 3) * (2 / 3) ^ 1818) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1818

theorem dc_neg_of_ge_m1818 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1818)) / 16 + G / (64 * 3 ^ 1818))
        + epeakE s 1818)
    (hs : 4933 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1818

theorem threshold_m1819 : epeakE 4935 1819 < (1 + (8 / 3) * (2 / 3) ^ 1819) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4935) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4935) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4935 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1818) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1819) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1820) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1819) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1819 {s : ℕ} (hs : 4935 ≤ s) :
    epeakE s 1819 < (1 + (8 / 3) * (2 / 3) ^ 1819) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1819

theorem dc_neg_of_ge_m1819 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1819)) / 16 + G / (64 * 3 ^ 1819))
        + epeakE s 1819)
    (hs : 4935 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1819

theorem threshold_m1820 : epeakE 4938 1820 < (1 + (8 / 3) * (2 / 3) ^ 1820) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4938) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4938) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4938 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1819) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1820) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1821) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1820) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1820 {s : ℕ} (hs : 4938 ≤ s) :
    epeakE s 1820 < (1 + (8 / 3) * (2 / 3) ^ 1820) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1820

theorem dc_neg_of_ge_m1820 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1820)) / 16 + G / (64 * 3 ^ 1820))
        + epeakE s 1820)
    (hs : 4938 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1820

theorem threshold_m1821 : epeakE 4941 1821 < (1 + (8 / 3) * (2 / 3) ^ 1821) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4941) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4941) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4941 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1820) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1821) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1822) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1821) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1821 {s : ℕ} (hs : 4941 ≤ s) :
    epeakE s 1821 < (1 + (8 / 3) * (2 / 3) ^ 1821) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1821

theorem dc_neg_of_ge_m1821 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1821)) / 16 + G / (64 * 3 ^ 1821))
        + epeakE s 1821)
    (hs : 4941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1821

theorem threshold_m1822 : epeakE 4944 1822 < (1 + (8 / 3) * (2 / 3) ^ 1822) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4944) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4944) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4944 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1821) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1822) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1823) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1822) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1822 {s : ℕ} (hs : 4944 ≤ s) :
    epeakE s 1822 < (1 + (8 / 3) * (2 / 3) ^ 1822) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1822

theorem dc_neg_of_ge_m1822 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1822)) / 16 + G / (64 * 3 ^ 1822))
        + epeakE s 1822)
    (hs : 4944 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1822

theorem threshold_m1823 : epeakE 4946 1823 < (1 + (8 / 3) * (2 / 3) ^ 1823) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4946) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4946) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4946 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1822) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1823) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1824) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1823) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1823 {s : ℕ} (hs : 4946 ≤ s) :
    epeakE s 1823 < (1 + (8 / 3) * (2 / 3) ^ 1823) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1823

theorem dc_neg_of_ge_m1823 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1823)) / 16 + G / (64 * 3 ^ 1823))
        + epeakE s 1823)
    (hs : 4946 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1823

end CollatzConjecture.EPeakDcThresholdsExt227
