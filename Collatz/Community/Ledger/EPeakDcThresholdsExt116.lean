import Collatz.Community.Ledger.EPeakDcThresholdsExt106

-- [lean-e] dc sign thresholds m=928..935, importing landed Ext106;
-- proof uses only epeakE + Ext2 lemmas. B-B0/P and fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt116

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m928 : epeakE 2521 928 < (1 + (8 / 3) * (2 / 3) ^ 928) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2521) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2521) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2521 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 927) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 928) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 929) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 928) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m928 {s : ℕ} (hs : 2521 ≤ s) :
    epeakE s 928 < (1 + (8 / 3) * (2 / 3) ^ 928) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m928

theorem dc_neg_of_ge_m928 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 928)) / 16 + G / (64 * 3 ^ 928))
        + epeakE s 928)
    (hs : 2521 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m928


theorem threshold_m929 : epeakE 2524 929 < (1 + (8 / 3) * (2 / 3) ^ 929) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2524) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2524) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2524 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 928) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 929) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 930) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 929) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m929 {s : ℕ} (hs : 2524 ≤ s) :
    epeakE s 929 < (1 + (8 / 3) * (2 / 3) ^ 929) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m929

theorem dc_neg_of_ge_m929 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 929)) / 16 + G / (64 * 3 ^ 929))
        + epeakE s 929)
    (hs : 2524 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m929


theorem threshold_m930 : epeakE 2527 930 < (1 + (8 / 3) * (2 / 3) ^ 930) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2527) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2527) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2527 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 929) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 930) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 931) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 930) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m930 {s : ℕ} (hs : 2527 ≤ s) :
    epeakE s 930 < (1 + (8 / 3) * (2 / 3) ^ 930) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m930

theorem dc_neg_of_ge_m930 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 930)) / 16 + G / (64 * 3 ^ 930))
        + epeakE s 930)
    (hs : 2527 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m930


theorem threshold_m931 : epeakE 2529 931 < (1 + (8 / 3) * (2 / 3) ^ 931) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2529) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2529) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2529 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 930) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 931) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 932) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 931) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m931 {s : ℕ} (hs : 2529 ≤ s) :
    epeakE s 931 < (1 + (8 / 3) * (2 / 3) ^ 931) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m931

theorem dc_neg_of_ge_m931 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 931)) / 16 + G / (64 * 3 ^ 931))
        + epeakE s 931)
    (hs : 2529 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m931


theorem threshold_m932 : epeakE 2532 932 < (1 + (8 / 3) * (2 / 3) ^ 932) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2532) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2532) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2532 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 931) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 932) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 933) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 932) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m932 {s : ℕ} (hs : 2532 ≤ s) :
    epeakE s 932 < (1 + (8 / 3) * (2 / 3) ^ 932) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m932

theorem dc_neg_of_ge_m932 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 932)) / 16 + G / (64 * 3 ^ 932))
        + epeakE s 932)
    (hs : 2532 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m932


theorem threshold_m933 : epeakE 2535 933 < (1 + (8 / 3) * (2 / 3) ^ 933) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2535) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2535) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2535 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 932) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 933) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 934) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 933) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m933 {s : ℕ} (hs : 2535 ≤ s) :
    epeakE s 933 < (1 + (8 / 3) * (2 / 3) ^ 933) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m933

theorem dc_neg_of_ge_m933 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 933)) / 16 + G / (64 * 3 ^ 933))
        + epeakE s 933)
    (hs : 2535 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m933


theorem threshold_m934 : epeakE 2538 934 < (1 + (8 / 3) * (2 / 3) ^ 934) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2538) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2538) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2538 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 933) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 934) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 935) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 934) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m934 {s : ℕ} (hs : 2538 ≤ s) :
    epeakE s 934 < (1 + (8 / 3) * (2 / 3) ^ 934) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m934

theorem dc_neg_of_ge_m934 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 934)) / 16 + G / (64 * 3 ^ 934))
        + epeakE s 934)
    (hs : 2538 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m934


theorem threshold_m935 : epeakE 2540 935 < (1 + (8 / 3) * (2 / 3) ^ 935) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2540) = ((((108 / 125 : ℝ))) ^ 128) ^ 19 * (((108 / 125 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2540) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2540 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 934) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 935) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 936) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 935) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m935 {s : ℕ} (hs : 2540 ≤ s) :
    epeakE s 935 < (1 + (8 / 3) * (2 / 3) ^ 935) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m935

theorem dc_neg_of_ge_m935 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 935)) / 16 + G / (64 * 3 ^ 935))
        + epeakE s 935)
    (hs : 2540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m935


end CollatzConjecture.EPeakDcThresholdsExt116
