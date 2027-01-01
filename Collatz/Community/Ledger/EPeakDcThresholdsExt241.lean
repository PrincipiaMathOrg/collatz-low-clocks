import Collatz.Community.Ledger.EPeakDcThresholdsExt232

-- dc thresholds, importing landed Ext232. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt241

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1928 : epeakE 5231 1928 < (1 + (8 / 3) * (2 / 3) ^ 1928) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5231) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5231) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5231 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1927) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1928) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1929) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1928) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1928 {s : ℕ} (hs : 5231 ≤ s) :
    epeakE s 1928 < (1 + (8 / 3) * (2 / 3) ^ 1928) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1928
theorem dc_neg_of_ge_m1928 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1928)) / 16 + G / (64 * 3 ^ 1928)) + epeakE s 1928)
    (hs : 5231 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1928


theorem threshold_m1929 : epeakE 5234 1929 < (1 + (8 / 3) * (2 / 3) ^ 1929) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5234) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5234) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5234 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1928) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1929) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1930) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1929) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1929 {s : ℕ} (hs : 5234 ≤ s) :
    epeakE s 1929 < (1 + (8 / 3) * (2 / 3) ^ 1929) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1929
theorem dc_neg_of_ge_m1929 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1929)) / 16 + G / (64 * 3 ^ 1929)) + epeakE s 1929)
    (hs : 5234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1929


theorem threshold_m1930 : epeakE 5236 1930 < (1 + (8 / 3) * (2 / 3) ^ 1930) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5236) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5236) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5236 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1929) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1930) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1931) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1930) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1930 {s : ℕ} (hs : 5236 ≤ s) :
    epeakE s 1930 < (1 + (8 / 3) * (2 / 3) ^ 1930) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1930
theorem dc_neg_of_ge_m1930 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1930)) / 16 + G / (64 * 3 ^ 1930)) + epeakE s 1930)
    (hs : 5236 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1930


theorem threshold_m1931 : epeakE 5239 1931 < (1 + (8 / 3) * (2 / 3) ^ 1931) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5239) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5239) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5239 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1930) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1931) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1932) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1931) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1931 {s : ℕ} (hs : 5239 ≤ s) :
    epeakE s 1931 < (1 + (8 / 3) * (2 / 3) ^ 1931) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1931
theorem dc_neg_of_ge_m1931 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1931)) / 16 + G / (64 * 3 ^ 1931)) + epeakE s 1931)
    (hs : 5239 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1931


theorem threshold_m1932 : epeakE 5242 1932 < (1 + (8 / 3) * (2 / 3) ^ 1932) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5242) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5242) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5242 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1931) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1932) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1933) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1932) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1932 {s : ℕ} (hs : 5242 ≤ s) :
    epeakE s 1932 < (1 + (8 / 3) * (2 / 3) ^ 1932) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1932
theorem dc_neg_of_ge_m1932 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1932)) / 16 + G / (64 * 3 ^ 1932)) + epeakE s 1932)
    (hs : 5242 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1932


theorem threshold_m1933 : epeakE 5244 1933 < (1 + (8 / 3) * (2 / 3) ^ 1933) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5244) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5244) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5244 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1932) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1933) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1934) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1933) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1933 {s : ℕ} (hs : 5244 ≤ s) :
    epeakE s 1933 < (1 + (8 / 3) * (2 / 3) ^ 1933) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1933
theorem dc_neg_of_ge_m1933 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1933)) / 16 + G / (64 * 3 ^ 1933)) + epeakE s 1933)
    (hs : 5244 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1933


theorem threshold_m1934 : epeakE 5247 1934 < (1 + (8 / 3) * (2 / 3) ^ 1934) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5247) = ((((108 / 125 : ℝ))) ^ 128) ^ 40 * (((108 / 125 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5247) = ((((2 / 3 : ℝ))) ^ 128) ^ 40 * (((2 / 3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5247 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1933) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1934) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1935) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1934) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1934 {s : ℕ} (hs : 5247 ≤ s) :
    epeakE s 1934 < (1 + (8 / 3) * (2 / 3) ^ 1934) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1934
theorem dc_neg_of_ge_m1934 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1934)) / 16 + G / (64 * 3 ^ 1934)) + epeakE s 1934)
    (hs : 5247 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1934


theorem threshold_m1935 : epeakE 5250 1935 < (1 + (8 / 3) * (2 / 3) ^ 1935) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5250) = ((((108 / 125 : ℝ))) ^ 128) ^ 41 * (((108 / 125 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5250) = ((((2 / 3 : ℝ))) ^ 128) ^ 41 * (((2 / 3 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5250 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1934) = ((((2 : ℝ))) ^ 128) ^ 15 * (((2 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1935) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1936) = ((((3 : ℝ))) ^ 128) ^ 15 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1935) = ((((2 / 3 : ℝ))) ^ 128) ^ 15 * (((2 / 3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1935 {s : ℕ} (hs : 5250 ≤ s) :
    epeakE s 1935 < (1 + (8 / 3) * (2 / 3) ^ 1935) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1935
theorem dc_neg_of_ge_m1935 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1935)) / 16 + G / (64 * 3 ^ 1935)) + epeakE s 1935)
    (hs : 5250 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1935


end CollatzConjecture.EPeakDcThresholdsExt241
