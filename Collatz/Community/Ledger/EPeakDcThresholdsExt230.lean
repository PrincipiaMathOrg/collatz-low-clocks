import Collatz.Community.Ledger.EPeakDcThresholdsExt215

/- [lean-e] dc sign thresholds m=1840..1847 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt230

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1840 : epeakE 4992 1840 < (1 + (8 / 3) * (2 / 3) ^ 1840) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4992) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4992) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4992 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1839) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1840) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1841) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1840) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1840 {s : ℕ} (hs : 4992 ≤ s) :
    epeakE s 1840 < (1 + (8 / 3) * (2 / 3) ^ 1840) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1840

theorem dc_neg_of_ge_m1840 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1840)) / 16 + G / (64 * 3 ^ 1840))
        + epeakE s 1840)
    (hs : 4992 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1840

theorem threshold_m1841 : epeakE 4995 1841 < (1 + (8 / 3) * (2 / 3) ^ 1841) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4995) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4995) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4995 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1840) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1841) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1842) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1841) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1841 {s : ℕ} (hs : 4995 ≤ s) :
    epeakE s 1841 < (1 + (8 / 3) * (2 / 3) ^ 1841) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1841

theorem dc_neg_of_ge_m1841 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1841)) / 16 + G / (64 * 3 ^ 1841))
        + epeakE s 1841)
    (hs : 4995 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1841

theorem threshold_m1842 : epeakE 4998 1842 < (1 + (8 / 3) * (2 / 3) ^ 1842) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4998) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4998) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4998 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1841) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1842) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1843) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1842) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1842 {s : ℕ} (hs : 4998 ≤ s) :
    epeakE s 1842 < (1 + (8 / 3) * (2 / 3) ^ 1842) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1842

theorem dc_neg_of_ge_m1842 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1842)) / 16 + G / (64 * 3 ^ 1842))
        + epeakE s 1842)
    (hs : 4998 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1842

theorem threshold_m1843 : epeakE 5001 1843 < (1 + (8 / 3) * (2 / 3) ^ 1843) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5001) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5001) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5001 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1842) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1843) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1844) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1843) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1843 {s : ℕ} (hs : 5001 ≤ s) :
    epeakE s 1843 < (1 + (8 / 3) * (2 / 3) ^ 1843) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1843

theorem dc_neg_of_ge_m1843 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1843)) / 16 + G / (64 * 3 ^ 1843))
        + epeakE s 1843)
    (hs : 5001 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1843

theorem threshold_m1844 : epeakE 5003 1844 < (1 + (8 / 3) * (2 / 3) ^ 1844) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5003) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5003) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5003 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1843) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1844) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1845) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1844) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1844 {s : ℕ} (hs : 5003 ≤ s) :
    epeakE s 1844 < (1 + (8 / 3) * (2 / 3) ^ 1844) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1844

theorem dc_neg_of_ge_m1844 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1844)) / 16 + G / (64 * 3 ^ 1844))
        + epeakE s 1844)
    (hs : 5003 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1844

theorem threshold_m1845 : epeakE 5006 1845 < (1 + (8 / 3) * (2 / 3) ^ 1845) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5006) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5006) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5006 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1844) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1845) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1846) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1845) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1845 {s : ℕ} (hs : 5006 ≤ s) :
    epeakE s 1845 < (1 + (8 / 3) * (2 / 3) ^ 1845) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1845

theorem dc_neg_of_ge_m1845 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1845)) / 16 + G / (64 * 3 ^ 1845))
        + epeakE s 1845)
    (hs : 5006 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1845

theorem threshold_m1846 : epeakE 5009 1846 < (1 + (8 / 3) * (2 / 3) ^ 1846) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5009) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5009) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5009 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1845) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1846) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1847) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1846) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1846 {s : ℕ} (hs : 5009 ≤ s) :
    epeakE s 1846 < (1 + (8 / 3) * (2 / 3) ^ 1846) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1846

theorem dc_neg_of_ge_m1846 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1846)) / 16 + G / (64 * 3 ^ 1846))
        + epeakE s 1846)
    (hs : 5009 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1846

theorem threshold_m1847 : epeakE 5011 1847 < (1 + (8 / 3) * (2 / 3) ^ 1847) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5011) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5011) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5011 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1846) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1847) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1848) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1847) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1847 {s : ℕ} (hs : 5011 ≤ s) :
    epeakE s 1847 < (1 + (8 / 3) * (2 / 3) ^ 1847) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1847

theorem dc_neg_of_ge_m1847 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1847)) / 16 + G / (64 * 3 ^ 1847))
        + epeakE s 1847)
    (hs : 5011 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1847

end CollatzConjecture.EPeakDcThresholdsExt230
