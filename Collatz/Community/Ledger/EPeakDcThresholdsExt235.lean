import Collatz.Community.Ledger.EPeakDcThresholdsExt224

/- [lean-e] dc sign thresholds m=1880..1887 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt224; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt235

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1880 : epeakE 5101 1880 < (1 + (8 / 3) * (2 / 3) ^ 1880) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5101) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5101) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5101 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1879) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1880) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1881) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1880) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1880 {s : ℕ} (hs : 5101 ≤ s) :
    epeakE s 1880 < (1 + (8 / 3) * (2 / 3) ^ 1880) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1880

theorem dc_neg_of_ge_m1880 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1880)) / 16 + G / (64 * 3 ^ 1880))
        + epeakE s 1880)
    (hs : 5101 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1880

theorem threshold_m1881 : epeakE 5103 1881 < (1 + (8 / 3) * (2 / 3) ^ 1881) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5103) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5103) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5103 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1880) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1881) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1882) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1881) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1881 {s : ℕ} (hs : 5103 ≤ s) :
    epeakE s 1881 < (1 + (8 / 3) * (2 / 3) ^ 1881) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1881

theorem dc_neg_of_ge_m1881 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1881)) / 16 + G / (64 * 3 ^ 1881))
        + epeakE s 1881)
    (hs : 5103 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1881

theorem threshold_m1882 : epeakE 5106 1882 < (1 + (8 / 3) * (2 / 3) ^ 1882) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5106) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5106) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5106 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1881) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1882) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1883) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1882) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1882 {s : ℕ} (hs : 5106 ≤ s) :
    epeakE s 1882 < (1 + (8 / 3) * (2 / 3) ^ 1882) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1882

theorem dc_neg_of_ge_m1882 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1882)) / 16 + G / (64 * 3 ^ 1882))
        + epeakE s 1882)
    (hs : 5106 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1882

theorem threshold_m1883 : epeakE 5109 1883 < (1 + (8 / 3) * (2 / 3) ^ 1883) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5109) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5109) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5109 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1882) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1883) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1884) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1883) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1883 {s : ℕ} (hs : 5109 ≤ s) :
    epeakE s 1883 < (1 + (8 / 3) * (2 / 3) ^ 1883) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1883

theorem dc_neg_of_ge_m1883 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1883)) / 16 + G / (64 * 3 ^ 1883))
        + epeakE s 1883)
    (hs : 5109 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1883

theorem threshold_m1884 : epeakE 5112 1884 < (1 + (8 / 3) * (2 / 3) ^ 1884) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5112) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5112) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5112 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1883) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1884) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1885) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1884) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1884 {s : ℕ} (hs : 5112 ≤ s) :
    epeakE s 1884 < (1 + (8 / 3) * (2 / 3) ^ 1884) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1884

theorem dc_neg_of_ge_m1884 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1884)) / 16 + G / (64 * 3 ^ 1884))
        + epeakE s 1884)
    (hs : 5112 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1884

theorem threshold_m1885 : epeakE 5114 1885 < (1 + (8 / 3) * (2 / 3) ^ 1885) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5114) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5114) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5114 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1884) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1885) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1886) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1885) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1885 {s : ℕ} (hs : 5114 ≤ s) :
    epeakE s 1885 < (1 + (8 / 3) * (2 / 3) ^ 1885) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1885

theorem dc_neg_of_ge_m1885 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1885)) / 16 + G / (64 * 3 ^ 1885))
        + epeakE s 1885)
    (hs : 5114 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1885

theorem threshold_m1886 : epeakE 5117 1886 < (1 + (8 / 3) * (2 / 3) ^ 1886) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5117) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5117) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5117 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1885) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1886) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1887) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1886) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1886 {s : ℕ} (hs : 5117 ≤ s) :
    epeakE s 1886 < (1 + (8 / 3) * (2 / 3) ^ 1886) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1886

theorem dc_neg_of_ge_m1886 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1886)) / 16 + G / (64 * 3 ^ 1886))
        + epeakE s 1886)
    (hs : 5117 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1886

theorem threshold_m1887 : epeakE 5120 1887 < (1 + (8 / 3) * (2 / 3) ^ 1887) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5120) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5120) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5120 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1886) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1887) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1888) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1887) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1887 {s : ℕ} (hs : 5120 ≤ s) :
    epeakE s 1887 < (1 + (8 / 3) * (2 / 3) ^ 1887) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1887

theorem dc_neg_of_ge_m1887 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1887)) / 16 + G / (64 * 3 ^ 1887))
        + epeakE s 1887)
    (hs : 5120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1887

end CollatzConjecture.EPeakDcThresholdsExt235
