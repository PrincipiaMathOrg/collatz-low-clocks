import Collatz.Community.Ledger.EPeakDcThresholdsExt233

/- [lean-e] dc sign thresholds m=1912..1919 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext234-238 held unlanded at claim time, imports landed Ext233 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt239

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1912 : epeakE 5187 1912 < (1 + (8 / 3) * (2 / 3) ^ 1912) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5187) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5187) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5187 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1911) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1912) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1913) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1912) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1912 {s : ℕ} (hs : 5187 ≤ s) :
    epeakE s 1912 < (1 + (8 / 3) * (2 / 3) ^ 1912) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1912

theorem dc_neg_of_ge_m1912 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1912)) / 16 + G / (64 * 3 ^ 1912))
        + epeakE s 1912)
    (hs : 5187 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1912

theorem threshold_m1913 : epeakE 5190 1913 < (1 + (8 / 3) * (2 / 3) ^ 1913) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5190) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5190) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5190 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1912) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1913) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1914) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1913) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1913 {s : ℕ} (hs : 5190 ≤ s) :
    epeakE s 1913 < (1 + (8 / 3) * (2 / 3) ^ 1913) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1913

theorem dc_neg_of_ge_m1913 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1913)) / 16 + G / (64 * 3 ^ 1913))
        + epeakE s 1913)
    (hs : 5190 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1913

theorem threshold_m1914 : epeakE 5193 1914 < (1 + (8 / 3) * (2 / 3) ^ 1914) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5193) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5193) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5193 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1913) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1914) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1915) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1914) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1914 {s : ℕ} (hs : 5193 ≤ s) :
    epeakE s 1914 < (1 + (8 / 3) * (2 / 3) ^ 1914) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1914

theorem dc_neg_of_ge_m1914 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1914)) / 16 + G / (64 * 3 ^ 1914))
        + epeakE s 1914)
    (hs : 5193 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1914

theorem threshold_m1915 : epeakE 5196 1915 < (1 + (8 / 3) * (2 / 3) ^ 1915) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5196) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5196) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5196 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1914) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1915) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1916) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1915) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1915 {s : ℕ} (hs : 5196 ≤ s) :
    epeakE s 1915 < (1 + (8 / 3) * (2 / 3) ^ 1915) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1915

theorem dc_neg_of_ge_m1915 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1915)) / 16 + G / (64 * 3 ^ 1915))
        + epeakE s 1915)
    (hs : 5196 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1915

theorem threshold_m1916 : epeakE 5198 1916 < (1 + (8 / 3) * (2 / 3) ^ 1916) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5198) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5198) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5198 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1915) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1916) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1917) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1916) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1916 {s : ℕ} (hs : 5198 ≤ s) :
    epeakE s 1916 < (1 + (8 / 3) * (2 / 3) ^ 1916) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1916

theorem dc_neg_of_ge_m1916 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1916)) / 16 + G / (64 * 3 ^ 1916))
        + epeakE s 1916)
    (hs : 5198 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1916

theorem threshold_m1917 : epeakE 5201 1917 < (1 + (8 / 3) * (2 / 3) ^ 1917) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5201) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5201) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5201 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1916) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1917) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1918) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1917) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1917 {s : ℕ} (hs : 5201 ≤ s) :
    epeakE s 1917 < (1 + (8 / 3) * (2 / 3) ^ 1917) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1917

theorem dc_neg_of_ge_m1917 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1917)) / 16 + G / (64 * 3 ^ 1917))
        + epeakE s 1917)
    (hs : 5201 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1917

theorem threshold_m1918 : epeakE 5204 1918 < (1 + (8 / 3) * (2 / 3) ^ 1918) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5204) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5204) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5204 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1917) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1918) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1919) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1918) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1918 {s : ℕ} (hs : 5204 ≤ s) :
    epeakE s 1918 < (1 + (8 / 3) * (2 / 3) ^ 1918) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1918

theorem dc_neg_of_ge_m1918 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1918)) / 16 + G / (64 * 3 ^ 1918))
        + epeakE s 1918)
    (hs : 5204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1918

theorem threshold_m1919 : epeakE 5206 1919 < (1 + (8 / 3) * (2 / 3) ^ 1919) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5206) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5206) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5206 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1918) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1919) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1920) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1919) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1919 {s : ℕ} (hs : 5206 ≤ s) :
    epeakE s 1919 < (1 + (8 / 3) * (2 / 3) ^ 1919) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1919

theorem dc_neg_of_ge_m1919 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1919)) / 16 + G / (64 * 3 ^ 1919))
        + epeakE s 1919)
    (hs : 5206 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1919

end CollatzConjecture.EPeakDcThresholdsExt239
