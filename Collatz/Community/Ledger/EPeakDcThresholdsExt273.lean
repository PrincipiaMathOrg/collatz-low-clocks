import Collatz.Community.Ledger.EPeakDcThresholdsExt263

-- dc thresholds, importing landed Ext263. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt273

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2184 : epeakE 5924 2184 < (1 + (8 / 3) * (2 / 3) ^ 2184) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5924) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5924) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5924 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2183) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2184) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2185) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2184) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2184 {s : ℕ} (hs : 5924 ≤ s) :
    epeakE s 2184 < (1 + (8 / 3) * (2 / 3) ^ 2184) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2184
theorem dc_neg_of_ge_m2184 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2184)) / 16 + G / (64 * 3 ^ 2184)) + epeakE s 2184)
    (hs : 5924 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2184


theorem threshold_m2185 : epeakE 5927 2185 < (1 + (8 / 3) * (2 / 3) ^ 2185) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5927) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5927) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5927 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2184) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2185) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2186) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2185) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2185 {s : ℕ} (hs : 5927 ≤ s) :
    epeakE s 2185 < (1 + (8 / 3) * (2 / 3) ^ 2185) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2185
theorem dc_neg_of_ge_m2185 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2185)) / 16 + G / (64 * 3 ^ 2185)) + epeakE s 2185)
    (hs : 5927 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2185


theorem threshold_m2186 : epeakE 5930 2186 < (1 + (8 / 3) * (2 / 3) ^ 2186) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5930) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5930) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5930 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2185) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2186) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2187) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2186) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2186 {s : ℕ} (hs : 5930 ≤ s) :
    epeakE s 2186 < (1 + (8 / 3) * (2 / 3) ^ 2186) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2186
theorem dc_neg_of_ge_m2186 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2186)) / 16 + G / (64 * 3 ^ 2186)) + epeakE s 2186)
    (hs : 5930 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2186


theorem threshold_m2187 : epeakE 5933 2187 < (1 + (8 / 3) * (2 / 3) ^ 2187) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5933) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5933) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5933 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2186) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2187) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2188) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2187) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2187 {s : ℕ} (hs : 5933 ≤ s) :
    epeakE s 2187 < (1 + (8 / 3) * (2 / 3) ^ 2187) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2187
theorem dc_neg_of_ge_m2187 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2187)) / 16 + G / (64 * 3 ^ 2187)) + epeakE s 2187)
    (hs : 5933 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2187


theorem threshold_m2188 : epeakE 5935 2188 < (1 + (8 / 3) * (2 / 3) ^ 2188) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5935) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5935) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5935 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2187) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2188) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2189) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2188) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2188 {s : ℕ} (hs : 5935 ≤ s) :
    epeakE s 2188 < (1 + (8 / 3) * (2 / 3) ^ 2188) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2188
theorem dc_neg_of_ge_m2188 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2188)) / 16 + G / (64 * 3 ^ 2188)) + epeakE s 2188)
    (hs : 5935 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2188


theorem threshold_m2189 : epeakE 5938 2189 < (1 + (8 / 3) * (2 / 3) ^ 2189) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5938) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5938) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5938 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2188) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2189) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2190) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2189) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2189 {s : ℕ} (hs : 5938 ≤ s) :
    epeakE s 2189 < (1 + (8 / 3) * (2 / 3) ^ 2189) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2189
theorem dc_neg_of_ge_m2189 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2189)) / 16 + G / (64 * 3 ^ 2189)) + epeakE s 2189)
    (hs : 5938 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2189


theorem threshold_m2190 : epeakE 5941 2190 < (1 + (8 / 3) * (2 / 3) ^ 2190) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5941) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5941) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5941 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2189) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2190) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2191) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2190) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2190 {s : ℕ} (hs : 5941 ≤ s) :
    epeakE s 2190 < (1 + (8 / 3) * (2 / 3) ^ 2190) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2190
theorem dc_neg_of_ge_m2190 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2190)) / 16 + G / (64 * 3 ^ 2190)) + epeakE s 2190)
    (hs : 5941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2190


theorem threshold_m2191 : epeakE 5943 2191 < (1 + (8 / 3) * (2 / 3) ^ 2191) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5943) = ((((108 / 125 : ℝ))) ^ 128) ^ 46 * (((108 / 125 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5943) = ((((2 / 3 : ℝ))) ^ 128) ^ 46 * (((2 / 3 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5943 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2190) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2191) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2192) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2191) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2191 {s : ℕ} (hs : 5943 ≤ s) :
    epeakE s 2191 < (1 + (8 / 3) * (2 / 3) ^ 2191) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2191
theorem dc_neg_of_ge_m2191 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2191)) / 16 + G / (64 * 3 ^ 2191)) + epeakE s 2191)
    (hs : 5943 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2191


end CollatzConjecture.EPeakDcThresholdsExt273
