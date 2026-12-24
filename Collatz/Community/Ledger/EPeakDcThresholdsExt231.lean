import Collatz.Community.Ledger.EPeakDcThresholdsExt221

/- [lean-e] dc sign thresholds m=1848..1855 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt221; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt231

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1848 : epeakE 5014 1848 < (1 + (8 / 3) * (2 / 3) ^ 1848) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5014) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5014) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5014 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1847) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1848) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1849) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1848) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1848 {s : ℕ} (hs : 5014 ≤ s) :
    epeakE s 1848 < (1 + (8 / 3) * (2 / 3) ^ 1848) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1848

theorem dc_neg_of_ge_m1848 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1848)) / 16 + G / (64 * 3 ^ 1848))
        + epeakE s 1848)
    (hs : 5014 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1848

theorem threshold_m1849 : epeakE 5017 1849 < (1 + (8 / 3) * (2 / 3) ^ 1849) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5017) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5017) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5017 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1848) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1849) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1850) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1849) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1849 {s : ℕ} (hs : 5017 ≤ s) :
    epeakE s 1849 < (1 + (8 / 3) * (2 / 3) ^ 1849) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1849

theorem dc_neg_of_ge_m1849 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1849)) / 16 + G / (64 * 3 ^ 1849))
        + epeakE s 1849)
    (hs : 5017 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1849

theorem threshold_m1850 : epeakE 5019 1850 < (1 + (8 / 3) * (2 / 3) ^ 1850) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5019) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5019) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5019 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1849) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1850) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1851) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1850) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1850 {s : ℕ} (hs : 5019 ≤ s) :
    epeakE s 1850 < (1 + (8 / 3) * (2 / 3) ^ 1850) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1850

theorem dc_neg_of_ge_m1850 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1850)) / 16 + G / (64 * 3 ^ 1850))
        + epeakE s 1850)
    (hs : 5019 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1850

theorem threshold_m1851 : epeakE 5022 1851 < (1 + (8 / 3) * (2 / 3) ^ 1851) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5022) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5022) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5022 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1850) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1851) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1852) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1851) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1851 {s : ℕ} (hs : 5022 ≤ s) :
    epeakE s 1851 < (1 + (8 / 3) * (2 / 3) ^ 1851) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1851

theorem dc_neg_of_ge_m1851 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1851)) / 16 + G / (64 * 3 ^ 1851))
        + epeakE s 1851)
    (hs : 5022 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1851

theorem threshold_m1852 : epeakE 5025 1852 < (1 + (8 / 3) * (2 / 3) ^ 1852) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5025) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5025) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5025 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1851) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1852) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1853) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1852) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1852 {s : ℕ} (hs : 5025 ≤ s) :
    epeakE s 1852 < (1 + (8 / 3) * (2 / 3) ^ 1852) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1852

theorem dc_neg_of_ge_m1852 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1852)) / 16 + G / (64 * 3 ^ 1852))
        + epeakE s 1852)
    (hs : 5025 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1852

theorem threshold_m1853 : epeakE 5028 1853 < (1 + (8 / 3) * (2 / 3) ^ 1853) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5028) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5028) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5028 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1852) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1853) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1854) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1853) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1853 {s : ℕ} (hs : 5028 ≤ s) :
    epeakE s 1853 < (1 + (8 / 3) * (2 / 3) ^ 1853) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1853

theorem dc_neg_of_ge_m1853 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1853)) / 16 + G / (64 * 3 ^ 1853))
        + epeakE s 1853)
    (hs : 5028 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1853

theorem threshold_m1854 : epeakE 5030 1854 < (1 + (8 / 3) * (2 / 3) ^ 1854) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5030) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5030) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5030 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1853) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1854) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1855) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1854) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1854 {s : ℕ} (hs : 5030 ≤ s) :
    epeakE s 1854 < (1 + (8 / 3) * (2 / 3) ^ 1854) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1854

theorem dc_neg_of_ge_m1854 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1854)) / 16 + G / (64 * 3 ^ 1854))
        + epeakE s 1854)
    (hs : 5030 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1854

theorem threshold_m1855 : epeakE 5033 1855 < (1 + (8 / 3) * (2 / 3) ^ 1855) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5033) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5033) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5033 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1854) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1855) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1856) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1855) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1855 {s : ℕ} (hs : 5033 ≤ s) :
    epeakE s 1855 < (1 + (8 / 3) * (2 / 3) ^ 1855) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1855

theorem dc_neg_of_ge_m1855 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1855)) / 16 + G / (64 * 3 ^ 1855))
        + epeakE s 1855)
    (hs : 5033 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1855

end CollatzConjecture.EPeakDcThresholdsExt231
