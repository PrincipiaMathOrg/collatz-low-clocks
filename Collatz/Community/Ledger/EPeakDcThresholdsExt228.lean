import Collatz.Community.Ledger.EPeakDcThresholdsExt218

-- [lean-e] dc sign thresholds m=1824..1831 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt218; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt228

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1824 : epeakE 4949 1824 < (1 + (8 / 3) * (2 / 3) ^ 1824) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4949) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4949) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4949 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1823) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1824) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1825) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1824) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1824 {s : ℕ} (hs : 4949 ≤ s) :
    epeakE s 1824 < (1 + (8 / 3) * (2 / 3) ^ 1824) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1824

theorem dc_neg_of_ge_m1824 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1824)) / 16 + G / (64 * 3 ^ 1824))
        + epeakE s 1824)
    (hs : 4949 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1824


theorem threshold_m1825 : epeakE 4952 1825 < (1 + (8 / 3) * (2 / 3) ^ 1825) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4952) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4952) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4952 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1824) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1825) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1826) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1825) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1825 {s : ℕ} (hs : 4952 ≤ s) :
    epeakE s 1825 < (1 + (8 / 3) * (2 / 3) ^ 1825) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1825

theorem dc_neg_of_ge_m1825 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1825)) / 16 + G / (64 * 3 ^ 1825))
        + epeakE s 1825)
    (hs : 4952 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1825


theorem threshold_m1826 : epeakE 4954 1826 < (1 + (8 / 3) * (2 / 3) ^ 1826) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4954) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4954) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4954 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1825) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1826) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1827) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1826) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1826 {s : ℕ} (hs : 4954 ≤ s) :
    epeakE s 1826 < (1 + (8 / 3) * (2 / 3) ^ 1826) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1826

theorem dc_neg_of_ge_m1826 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1826)) / 16 + G / (64 * 3 ^ 1826))
        + epeakE s 1826)
    (hs : 4954 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1826


theorem threshold_m1827 : epeakE 4957 1827 < (1 + (8 / 3) * (2 / 3) ^ 1827) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4957) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4957) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4957 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1826) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1827) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1828) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1827) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1827 {s : ℕ} (hs : 4957 ≤ s) :
    epeakE s 1827 < (1 + (8 / 3) * (2 / 3) ^ 1827) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1827

theorem dc_neg_of_ge_m1827 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1827)) / 16 + G / (64 * 3 ^ 1827))
        + epeakE s 1827)
    (hs : 4957 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1827


theorem threshold_m1828 : epeakE 4960 1828 < (1 + (8 / 3) * (2 / 3) ^ 1828) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4960) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4960) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4960 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1827) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1828) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1829) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1828) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1828 {s : ℕ} (hs : 4960 ≤ s) :
    epeakE s 1828 < (1 + (8 / 3) * (2 / 3) ^ 1828) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1828

theorem dc_neg_of_ge_m1828 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1828)) / 16 + G / (64 * 3 ^ 1828))
        + epeakE s 1828)
    (hs : 4960 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1828


theorem threshold_m1829 : epeakE 4963 1829 < (1 + (8 / 3) * (2 / 3) ^ 1829) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4963) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4963) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4963 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1828) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1829) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1830) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1829) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1829 {s : ℕ} (hs : 4963 ≤ s) :
    epeakE s 1829 < (1 + (8 / 3) * (2 / 3) ^ 1829) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1829

theorem dc_neg_of_ge_m1829 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1829)) / 16 + G / (64 * 3 ^ 1829))
        + epeakE s 1829)
    (hs : 4963 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1829


theorem threshold_m1830 : epeakE 4965 1830 < (1 + (8 / 3) * (2 / 3) ^ 1830) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4965) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4965) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4965 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1829) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1830) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1831) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1830) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1830 {s : ℕ} (hs : 4965 ≤ s) :
    epeakE s 1830 < (1 + (8 / 3) * (2 / 3) ^ 1830) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1830

theorem dc_neg_of_ge_m1830 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1830)) / 16 + G / (64 * 3 ^ 1830))
        + epeakE s 1830)
    (hs : 4965 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1830


theorem threshold_m1831 : epeakE 4968 1831 < (1 + (8 / 3) * (2 / 3) ^ 1831) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4968) = (((108 / 125 : ℝ)) ^ 128) ^ 38 * ((108 / 125 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4968) = (((2 / 3 : ℝ)) ^ 128) ^ 38 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4968 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1830) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1831) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1832) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1831) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1831 {s : ℕ} (hs : 4968 ≤ s) :
    epeakE s 1831 < (1 + (8 / 3) * (2 / 3) ^ 1831) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1831

theorem dc_neg_of_ge_m1831 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1831)) / 16 + G / (64 * 3 ^ 1831))
        + epeakE s 1831)
    (hs : 4968 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1831


end CollatzConjecture.EPeakDcThresholdsExt228
