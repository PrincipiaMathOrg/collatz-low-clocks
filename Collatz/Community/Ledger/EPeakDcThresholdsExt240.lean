import Collatz.Community.Ledger.EPeakDcThresholdsExt231

/- [lean-e] dc sign thresholds m=1920..1927 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt231; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt240

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1920 : epeakE 5209 1920 < (1 + (8 / 3) * (2 / 3) ^ 1920) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5209) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5209) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5209 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1919) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1920) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1921) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1920) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1920 {s : ℕ} (hs : 5209 ≤ s) :
    epeakE s 1920 < (1 + (8 / 3) * (2 / 3) ^ 1920) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1920

theorem dc_neg_of_ge_m1920 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1920)) / 16 + G / (64 * 3 ^ 1920))
        + epeakE s 1920)
    (hs : 5209 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1920

theorem threshold_m1921 : epeakE 5212 1921 < (1 + (8 / 3) * (2 / 3) ^ 1921) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5212) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5212) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5212 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1920) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1921) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1922) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1921) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1921 {s : ℕ} (hs : 5212 ≤ s) :
    epeakE s 1921 < (1 + (8 / 3) * (2 / 3) ^ 1921) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1921

theorem dc_neg_of_ge_m1921 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1921)) / 16 + G / (64 * 3 ^ 1921))
        + epeakE s 1921)
    (hs : 5212 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1921

theorem threshold_m1922 : epeakE 5215 1922 < (1 + (8 / 3) * (2 / 3) ^ 1922) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5215) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5215) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5215 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1921) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1922) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1923) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1922) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1922 {s : ℕ} (hs : 5215 ≤ s) :
    epeakE s 1922 < (1 + (8 / 3) * (2 / 3) ^ 1922) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1922

theorem dc_neg_of_ge_m1922 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1922)) / 16 + G / (64 * 3 ^ 1922))
        + epeakE s 1922)
    (hs : 5215 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1922

theorem threshold_m1923 : epeakE 5217 1923 < (1 + (8 / 3) * (2 / 3) ^ 1923) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5217) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5217) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5217 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1922) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1923) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1924) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1923) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1923 {s : ℕ} (hs : 5217 ≤ s) :
    epeakE s 1923 < (1 + (8 / 3) * (2 / 3) ^ 1923) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1923

theorem dc_neg_of_ge_m1923 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1923)) / 16 + G / (64 * 3 ^ 1923))
        + epeakE s 1923)
    (hs : 5217 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1923

theorem threshold_m1924 : epeakE 5220 1924 < (1 + (8 / 3) * (2 / 3) ^ 1924) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5220) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5220) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5220 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1923) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1924) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1925) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1924) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1924 {s : ℕ} (hs : 5220 ≤ s) :
    epeakE s 1924 < (1 + (8 / 3) * (2 / 3) ^ 1924) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1924

theorem dc_neg_of_ge_m1924 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1924)) / 16 + G / (64 * 3 ^ 1924))
        + epeakE s 1924)
    (hs : 5220 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1924

theorem threshold_m1925 : epeakE 5223 1925 < (1 + (8 / 3) * (2 / 3) ^ 1925) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5223) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5223) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5223 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1924) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1925) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1926) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1925) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1925 {s : ℕ} (hs : 5223 ≤ s) :
    epeakE s 1925 < (1 + (8 / 3) * (2 / 3) ^ 1925) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1925

theorem dc_neg_of_ge_m1925 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1925)) / 16 + G / (64 * 3 ^ 1925))
        + epeakE s 1925)
    (hs : 5223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1925

theorem threshold_m1926 : epeakE 5225 1926 < (1 + (8 / 3) * (2 / 3) ^ 1926) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5225) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5225) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5225 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1925) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1926) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1927) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1926) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1926 {s : ℕ} (hs : 5225 ≤ s) :
    epeakE s 1926 < (1 + (8 / 3) * (2 / 3) ^ 1926) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1926

theorem dc_neg_of_ge_m1926 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1926)) / 16 + G / (64 * 3 ^ 1926))
        + epeakE s 1926)
    (hs : 5225 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1926

theorem threshold_m1927 : epeakE 5228 1927 < (1 + (8 / 3) * (2 / 3) ^ 1927) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5228) = ((108 / 125 : ℝ) ^ 128) ^ 40 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5228) = ((2 / 3 : ℝ) ^ 128) ^ 40 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5228 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1926) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1927) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1928) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1927) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1927 {s : ℕ} (hs : 5228 ≤ s) :
    epeakE s 1927 < (1 + (8 / 3) * (2 / 3) ^ 1927) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1927

theorem dc_neg_of_ge_m1927 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1927)) / 16 + G / (64 * 3 ^ 1927))
        + epeakE s 1927)
    (hs : 5228 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1927

end CollatzConjecture.EPeakDcThresholdsExt240
