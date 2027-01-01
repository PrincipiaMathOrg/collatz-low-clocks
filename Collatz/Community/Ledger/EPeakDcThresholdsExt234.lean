import Collatz.Community.Ledger.EPeakDcThresholdsExt226

/- [lean-e] dc sign thresholds m=1872..1879 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt226; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt234

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1872 : epeakE 5079 1872 < (1 + (8 / 3) * (2 / 3) ^ 1872) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5079) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5079) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5079 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1871) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1872) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1873) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1872) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1872 {s : ℕ} (hs : 5079 ≤ s) :
    epeakE s 1872 < (1 + (8 / 3) * (2 / 3) ^ 1872) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1872

theorem dc_neg_of_ge_m1872 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1872)) / 16 + G / (64 * 3 ^ 1872))
        + epeakE s 1872)
    (hs : 5079 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1872

theorem threshold_m1873 : epeakE 5082 1873 < (1 + (8 / 3) * (2 / 3) ^ 1873) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5082) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5082) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5082 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1872) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1873) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1874) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1873) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1873 {s : ℕ} (hs : 5082 ≤ s) :
    epeakE s 1873 < (1 + (8 / 3) * (2 / 3) ^ 1873) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1873

theorem dc_neg_of_ge_m1873 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1873)) / 16 + G / (64 * 3 ^ 1873))
        + epeakE s 1873)
    (hs : 5082 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1873

theorem threshold_m1874 : epeakE 5085 1874 < (1 + (8 / 3) * (2 / 3) ^ 1874) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5085) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5085) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5085 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1873) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1874) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1875) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1874) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1874 {s : ℕ} (hs : 5085 ≤ s) :
    epeakE s 1874 < (1 + (8 / 3) * (2 / 3) ^ 1874) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1874

theorem dc_neg_of_ge_m1874 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1874)) / 16 + G / (64 * 3 ^ 1874))
        + epeakE s 1874)
    (hs : 5085 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1874

theorem threshold_m1875 : epeakE 5087 1875 < (1 + (8 / 3) * (2 / 3) ^ 1875) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5087) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5087) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5087 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1874) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1875) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1876) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1875) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1875 {s : ℕ} (hs : 5087 ≤ s) :
    epeakE s 1875 < (1 + (8 / 3) * (2 / 3) ^ 1875) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1875

theorem dc_neg_of_ge_m1875 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1875)) / 16 + G / (64 * 3 ^ 1875))
        + epeakE s 1875)
    (hs : 5087 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1875

theorem threshold_m1876 : epeakE 5090 1876 < (1 + (8 / 3) * (2 / 3) ^ 1876) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5090) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5090) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5090 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1875) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1876) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1877) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1876) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1876 {s : ℕ} (hs : 5090 ≤ s) :
    epeakE s 1876 < (1 + (8 / 3) * (2 / 3) ^ 1876) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1876

theorem dc_neg_of_ge_m1876 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1876)) / 16 + G / (64 * 3 ^ 1876))
        + epeakE s 1876)
    (hs : 5090 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1876

theorem threshold_m1877 : epeakE 5093 1877 < (1 + (8 / 3) * (2 / 3) ^ 1877) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5093) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5093) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5093 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1876) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1877) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1878) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1877) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1877 {s : ℕ} (hs : 5093 ≤ s) :
    epeakE s 1877 < (1 + (8 / 3) * (2 / 3) ^ 1877) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1877

theorem dc_neg_of_ge_m1877 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1877)) / 16 + G / (64 * 3 ^ 1877))
        + epeakE s 1877)
    (hs : 5093 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1877

theorem threshold_m1878 : epeakE 5095 1878 < (1 + (8 / 3) * (2 / 3) ^ 1878) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5095) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5095) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5095 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1877) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1878) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1879) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1878) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1878 {s : ℕ} (hs : 5095 ≤ s) :
    epeakE s 1878 < (1 + (8 / 3) * (2 / 3) ^ 1878) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1878

theorem dc_neg_of_ge_m1878 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1878)) / 16 + G / (64 * 3 ^ 1878))
        + epeakE s 1878)
    (hs : 5095 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1878

theorem threshold_m1879 : epeakE 5098 1879 < (1 + (8 / 3) * (2 / 3) ^ 1879) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5098) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5098) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5098 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1878) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1879) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1880) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1879) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1879 {s : ℕ} (hs : 5098 ≤ s) :
    epeakE s 1879 < (1 + (8 / 3) * (2 / 3) ^ 1879) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1879

theorem dc_neg_of_ge_m1879 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1879)) / 16 + G / (64 * 3 ^ 1879))
        + epeakE s 1879)
    (hs : 5098 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1879

end CollatzConjecture.EPeakDcThresholdsExt234
