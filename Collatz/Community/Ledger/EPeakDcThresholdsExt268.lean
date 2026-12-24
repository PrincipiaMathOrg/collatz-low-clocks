import Collatz.Community.Ledger.EPeakDcThresholdsExt261

/- [lean-e] dc sign thresholds m=2144..2151 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt261; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt268

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2144 : epeakE 5816 2144 < (1 + (8 / 3) * (2 / 3) ^ 2144) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5816) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5816) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5816 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2143) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2144) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2145) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2144) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2144 {s : ℕ} (hs : 5816 ≤ s) :
    epeakE s 2144 < (1 + (8 / 3) * (2 / 3) ^ 2144) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2144

theorem dc_neg_of_ge_m2144 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2144)) / 16 + G / (64 * 3 ^ 2144))
        + epeakE s 2144)
    (hs : 5816 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2144

theorem threshold_m2145 : epeakE 5819 2145 < (1 + (8 / 3) * (2 / 3) ^ 2145) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5819) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5819) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5819 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2144) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2145) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2146) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2145) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2145 {s : ℕ} (hs : 5819 ≤ s) :
    epeakE s 2145 < (1 + (8 / 3) * (2 / 3) ^ 2145) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2145

theorem dc_neg_of_ge_m2145 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2145)) / 16 + G / (64 * 3 ^ 2145))
        + epeakE s 2145)
    (hs : 5819 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2145

theorem threshold_m2146 : epeakE 5821 2146 < (1 + (8 / 3) * (2 / 3) ^ 2146) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5821) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5821) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5821 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2145) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2146) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2147) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2146) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2146 {s : ℕ} (hs : 5821 ≤ s) :
    epeakE s 2146 < (1 + (8 / 3) * (2 / 3) ^ 2146) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2146

theorem dc_neg_of_ge_m2146 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2146)) / 16 + G / (64 * 3 ^ 2146))
        + epeakE s 2146)
    (hs : 5821 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2146

theorem threshold_m2147 : epeakE 5824 2147 < (1 + (8 / 3) * (2 / 3) ^ 2147) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5824) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5824) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5824 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2146) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2147) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2148) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2147) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2147 {s : ℕ} (hs : 5824 ≤ s) :
    epeakE s 2147 < (1 + (8 / 3) * (2 / 3) ^ 2147) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2147

theorem dc_neg_of_ge_m2147 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2147)) / 16 + G / (64 * 3 ^ 2147))
        + epeakE s 2147)
    (hs : 5824 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2147

theorem threshold_m2148 : epeakE 5827 2148 < (1 + (8 / 3) * (2 / 3) ^ 2148) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5827) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5827) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5827 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2147) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2148) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2149) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2148) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2148 {s : ℕ} (hs : 5827 ≤ s) :
    epeakE s 2148 < (1 + (8 / 3) * (2 / 3) ^ 2148) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2148

theorem dc_neg_of_ge_m2148 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2148)) / 16 + G / (64 * 3 ^ 2148))
        + epeakE s 2148)
    (hs : 5827 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2148

theorem threshold_m2149 : epeakE 5830 2149 < (1 + (8 / 3) * (2 / 3) ^ 2149) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5830) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5830) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5830 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2148) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2149) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2150) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2149) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2149 {s : ℕ} (hs : 5830 ≤ s) :
    epeakE s 2149 < (1 + (8 / 3) * (2 / 3) ^ 2149) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2149

theorem dc_neg_of_ge_m2149 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2149)) / 16 + G / (64 * 3 ^ 2149))
        + epeakE s 2149)
    (hs : 5830 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2149

theorem threshold_m2150 : epeakE 5832 2150 < (1 + (8 / 3) * (2 / 3) ^ 2150) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5832) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5832) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5832 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2149) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2150) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2151) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2150) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2150 {s : ℕ} (hs : 5832 ≤ s) :
    epeakE s 2150 < (1 + (8 / 3) * (2 / 3) ^ 2150) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2150

theorem dc_neg_of_ge_m2150 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2150)) / 16 + G / (64 * 3 ^ 2150))
        + epeakE s 2150)
    (hs : 5832 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2150

theorem threshold_m2151 : epeakE 5835 2151 < (1 + (8 / 3) * (2 / 3) ^ 2151) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5835) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5835) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5835 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2150) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2151) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2152) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2151) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2151 {s : ℕ} (hs : 5835 ≤ s) :
    epeakE s 2151 < (1 + (8 / 3) * (2 / 3) ^ 2151) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2151

theorem dc_neg_of_ge_m2151 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2151)) / 16 + G / (64 * 3 ^ 2151))
        + epeakE s 2151)
    (hs : 5835 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2151

end CollatzConjecture.EPeakDcThresholdsExt268
