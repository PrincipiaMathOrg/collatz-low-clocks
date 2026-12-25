import Collatz.Community.Ledger.EPeakDcThresholdsExt245

/- [lean-e] dc sign thresholds m=2160..2167 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt270

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2160 : epeakE 5859 2160 < (1 + (8 / 3) * (2 / 3) ^ 2160) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5859) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5859) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5859 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2159) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2160) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2161) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2160) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2160 {s : ℕ} (hs : 5859 ≤ s) :
    epeakE s 2160 < (1 + (8 / 3) * (2 / 3) ^ 2160) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2160

theorem dc_neg_of_ge_m2160 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2160)) / 16 + G / (64 * 3 ^ 2160))
        + epeakE s 2160)
    (hs : 5859 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2160

theorem threshold_m2161 : epeakE 5862 2161 < (1 + (8 / 3) * (2 / 3) ^ 2161) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5862) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5862) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5862 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2160) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2161) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2162) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2161) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2161 {s : ℕ} (hs : 5862 ≤ s) :
    epeakE s 2161 < (1 + (8 / 3) * (2 / 3) ^ 2161) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2161

theorem dc_neg_of_ge_m2161 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2161)) / 16 + G / (64 * 3 ^ 2161))
        + epeakE s 2161)
    (hs : 5862 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2161

theorem threshold_m2162 : epeakE 5865 2162 < (1 + (8 / 3) * (2 / 3) ^ 2162) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5865) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5865) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5865 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2161) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2162) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2163) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2162) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2162 {s : ℕ} (hs : 5865 ≤ s) :
    epeakE s 2162 < (1 + (8 / 3) * (2 / 3) ^ 2162) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2162

theorem dc_neg_of_ge_m2162 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2162)) / 16 + G / (64 * 3 ^ 2162))
        + epeakE s 2162)
    (hs : 5865 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2162

theorem threshold_m2163 : epeakE 5868 2163 < (1 + (8 / 3) * (2 / 3) ^ 2163) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5868) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5868) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5868 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2162) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2163) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2164) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2163) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2163 {s : ℕ} (hs : 5868 ≤ s) :
    epeakE s 2163 < (1 + (8 / 3) * (2 / 3) ^ 2163) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2163

theorem dc_neg_of_ge_m2163 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2163)) / 16 + G / (64 * 3 ^ 2163))
        + epeakE s 2163)
    (hs : 5868 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2163

theorem threshold_m2164 : epeakE 5870 2164 < (1 + (8 / 3) * (2 / 3) ^ 2164) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5870) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5870) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5870 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2163) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2164) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2165) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2164) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2164 {s : ℕ} (hs : 5870 ≤ s) :
    epeakE s 2164 < (1 + (8 / 3) * (2 / 3) ^ 2164) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2164

theorem dc_neg_of_ge_m2164 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2164)) / 16 + G / (64 * 3 ^ 2164))
        + epeakE s 2164)
    (hs : 5870 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2164

theorem threshold_m2165 : epeakE 5873 2165 < (1 + (8 / 3) * (2 / 3) ^ 2165) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5873) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5873) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5873 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2164) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2165) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2166) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2165) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2165 {s : ℕ} (hs : 5873 ≤ s) :
    epeakE s 2165 < (1 + (8 / 3) * (2 / 3) ^ 2165) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2165

theorem dc_neg_of_ge_m2165 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2165)) / 16 + G / (64 * 3 ^ 2165))
        + epeakE s 2165)
    (hs : 5873 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2165

theorem threshold_m2166 : epeakE 5876 2166 < (1 + (8 / 3) * (2 / 3) ^ 2166) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5876) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5876) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5876 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2165) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2166) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2167) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2166) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2166 {s : ℕ} (hs : 5876 ≤ s) :
    epeakE s 2166 < (1 + (8 / 3) * (2 / 3) ^ 2166) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2166

theorem dc_neg_of_ge_m2166 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2166)) / 16 + G / (64 * 3 ^ 2166))
        + epeakE s 2166)
    (hs : 5876 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2166

theorem threshold_m2167 : epeakE 5878 2167 < (1 + (8 / 3) * (2 / 3) ^ 2167) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5878) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5878) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5878 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2166) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2167) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2168) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2167) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2167 {s : ℕ} (hs : 5878 ≤ s) :
    epeakE s 2167 < (1 + (8 / 3) * (2 / 3) ^ 2167) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2167

theorem dc_neg_of_ge_m2167 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2167)) / 16 + G / (64 * 3 ^ 2167))
        + epeakE s 2167)
    (hs : 5878 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2167

end CollatzConjecture.EPeakDcThresholdsExt270
