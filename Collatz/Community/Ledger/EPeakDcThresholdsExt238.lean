import Collatz.Community.Ledger.EPeakDcThresholdsExt227

/- [lean-e] dc sign thresholds m=1904..1911 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt238

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1904 : epeakE 5166 1904 < (1 + (8 / 3) * (2 / 3) ^ 1904) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5166) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5166) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5166 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1903) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1904) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1905) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1904) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1904 {s : ℕ} (hs : 5166 ≤ s) :
    epeakE s 1904 < (1 + (8 / 3) * (2 / 3) ^ 1904) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1904

theorem dc_neg_of_ge_m1904 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1904)) / 16 + G / (64 * 3 ^ 1904))
        + epeakE s 1904)
    (hs : 5166 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1904

theorem threshold_m1905 : epeakE 5169 1905 < (1 + (8 / 3) * (2 / 3) ^ 1905) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5169) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5169) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5169 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1904) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1905) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1906) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1905) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1905 {s : ℕ} (hs : 5169 ≤ s) :
    epeakE s 1905 < (1 + (8 / 3) * (2 / 3) ^ 1905) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1905

theorem dc_neg_of_ge_m1905 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1905)) / 16 + G / (64 * 3 ^ 1905))
        + epeakE s 1905)
    (hs : 5169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1905

theorem threshold_m1906 : epeakE 5171 1906 < (1 + (8 / 3) * (2 / 3) ^ 1906) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5171) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5171) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5171 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1905) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1906) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1907) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1906) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1906 {s : ℕ} (hs : 5171 ≤ s) :
    epeakE s 1906 < (1 + (8 / 3) * (2 / 3) ^ 1906) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1906

theorem dc_neg_of_ge_m1906 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1906)) / 16 + G / (64 * 3 ^ 1906))
        + epeakE s 1906)
    (hs : 5171 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1906

theorem threshold_m1907 : epeakE 5174 1907 < (1 + (8 / 3) * (2 / 3) ^ 1907) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5174) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5174) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5174 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1906) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1907) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1908) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1907) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1907 {s : ℕ} (hs : 5174 ≤ s) :
    epeakE s 1907 < (1 + (8 / 3) * (2 / 3) ^ 1907) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1907

theorem dc_neg_of_ge_m1907 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1907)) / 16 + G / (64 * 3 ^ 1907))
        + epeakE s 1907)
    (hs : 5174 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1907

theorem threshold_m1908 : epeakE 5177 1908 < (1 + (8 / 3) * (2 / 3) ^ 1908) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5177) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5177) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5177 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1907) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1908) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1909) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1908) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1908 {s : ℕ} (hs : 5177 ≤ s) :
    epeakE s 1908 < (1 + (8 / 3) * (2 / 3) ^ 1908) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1908

theorem dc_neg_of_ge_m1908 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1908)) / 16 + G / (64 * 3 ^ 1908))
        + epeakE s 1908)
    (hs : 5177 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1908

theorem threshold_m1909 : epeakE 5179 1909 < (1 + (8 / 3) * (2 / 3) ^ 1909) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5179) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5179) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5179 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1908) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1909) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1910) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1909) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1909 {s : ℕ} (hs : 5179 ≤ s) :
    epeakE s 1909 < (1 + (8 / 3) * (2 / 3) ^ 1909) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1909

theorem dc_neg_of_ge_m1909 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1909)) / 16 + G / (64 * 3 ^ 1909))
        + epeakE s 1909)
    (hs : 5179 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1909

theorem threshold_m1910 : epeakE 5182 1910 < (1 + (8 / 3) * (2 / 3) ^ 1910) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5182) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5182) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5182 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1909) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1910) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1911) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1910) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1910 {s : ℕ} (hs : 5182 ≤ s) :
    epeakE s 1910 < (1 + (8 / 3) * (2 / 3) ^ 1910) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1910

theorem dc_neg_of_ge_m1910 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1910)) / 16 + G / (64 * 3 ^ 1910))
        + epeakE s 1910)
    (hs : 5182 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1910

theorem threshold_m1911 : epeakE 5185 1911 < (1 + (8 / 3) * (2 / 3) ^ 1911) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5185) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5185) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5185 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1910) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1911) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1912) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1911) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1911 {s : ℕ} (hs : 5185 ≤ s) :
    epeakE s 1911 < (1 + (8 / 3) * (2 / 3) ^ 1911) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1911

theorem dc_neg_of_ge_m1911 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1911)) / 16 + G / (64 * 3 ^ 1911))
        + epeakE s 1911)
    (hs : 5185 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1911

end CollatzConjecture.EPeakDcThresholdsExt238
