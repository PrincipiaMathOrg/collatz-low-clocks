import Collatz.Community.Ledger.EPeakDcThresholdsExt223

/- [lean-e] dc sign thresholds m=1832..1839 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext224-228 held unlanded at claim time, imports landed Ext223 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt229

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1832 : epeakE 4971 1832 < (1 + (8 / 3) * (2 / 3) ^ 1832) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4971) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4971) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4971 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1831) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1832) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1833) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1832) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1832 {s : ℕ} (hs : 4971 ≤ s) :
    epeakE s 1832 < (1 + (8 / 3) * (2 / 3) ^ 1832) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1832

theorem dc_neg_of_ge_m1832 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1832)) / 16 + G / (64 * 3 ^ 1832))
        + epeakE s 1832)
    (hs : 4971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1832

theorem threshold_m1833 : epeakE 4973 1833 < (1 + (8 / 3) * (2 / 3) ^ 1833) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4973) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4973) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4973 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1832) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1833) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1834) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1833) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1833 {s : ℕ} (hs : 4973 ≤ s) :
    epeakE s 1833 < (1 + (8 / 3) * (2 / 3) ^ 1833) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1833

theorem dc_neg_of_ge_m1833 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1833)) / 16 + G / (64 * 3 ^ 1833))
        + epeakE s 1833)
    (hs : 4973 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1833

theorem threshold_m1834 : epeakE 4976 1834 < (1 + (8 / 3) * (2 / 3) ^ 1834) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4976) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4976) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4976 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1833) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1834) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1835) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1834) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1834 {s : ℕ} (hs : 4976 ≤ s) :
    epeakE s 1834 < (1 + (8 / 3) * (2 / 3) ^ 1834) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1834

theorem dc_neg_of_ge_m1834 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1834)) / 16 + G / (64 * 3 ^ 1834))
        + epeakE s 1834)
    (hs : 4976 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1834

theorem threshold_m1835 : epeakE 4979 1835 < (1 + (8 / 3) * (2 / 3) ^ 1835) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4979) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4979) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4979 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1834) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1835) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1836) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1835) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1835 {s : ℕ} (hs : 4979 ≤ s) :
    epeakE s 1835 < (1 + (8 / 3) * (2 / 3) ^ 1835) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1835

theorem dc_neg_of_ge_m1835 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1835)) / 16 + G / (64 * 3 ^ 1835))
        + epeakE s 1835)
    (hs : 4979 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1835

theorem threshold_m1836 : epeakE 4982 1836 < (1 + (8 / 3) * (2 / 3) ^ 1836) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4982) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4982) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4982 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1835) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1836) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1837) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1836) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1836 {s : ℕ} (hs : 4982 ≤ s) :
    epeakE s 1836 < (1 + (8 / 3) * (2 / 3) ^ 1836) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1836

theorem dc_neg_of_ge_m1836 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1836)) / 16 + G / (64 * 3 ^ 1836))
        + epeakE s 1836)
    (hs : 4982 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1836

theorem threshold_m1837 : epeakE 4984 1837 < (1 + (8 / 3) * (2 / 3) ^ 1837) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4984) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4984) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4984 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1836) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1837) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1838) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1837) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1837 {s : ℕ} (hs : 4984 ≤ s) :
    epeakE s 1837 < (1 + (8 / 3) * (2 / 3) ^ 1837) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1837

theorem dc_neg_of_ge_m1837 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1837)) / 16 + G / (64 * 3 ^ 1837))
        + epeakE s 1837)
    (hs : 4984 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1837

theorem threshold_m1838 : epeakE 4987 1838 < (1 + (8 / 3) * (2 / 3) ^ 1838) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4987) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4987) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4987 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1837) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1838) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1839) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1838) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1838 {s : ℕ} (hs : 4987 ≤ s) :
    epeakE s 1838 < (1 + (8 / 3) * (2 / 3) ^ 1838) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1838

theorem dc_neg_of_ge_m1838 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1838)) / 16 + G / (64 * 3 ^ 1838))
        + epeakE s 1838)
    (hs : 4987 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1838

theorem threshold_m1839 : epeakE 4990 1839 < (1 + (8 / 3) * (2 / 3) ^ 1839) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4990) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4990) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4990 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1838) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1839) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1840) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1839) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1839 {s : ℕ} (hs : 4990 ≤ s) :
    epeakE s 1839 < (1 + (8 / 3) * (2 / 3) ^ 1839) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1839

theorem dc_neg_of_ge_m1839 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1839)) / 16 + G / (64 * 3 ^ 1839))
        + epeakE s 1839)
    (hs : 4990 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1839

end CollatzConjecture.EPeakDcThresholdsExt229
