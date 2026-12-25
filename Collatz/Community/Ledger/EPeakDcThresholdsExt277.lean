import Collatz.Community.Ledger.EPeakDcThresholdsExt268

/- [lean-e] dc sign thresholds m=2216..2223 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt268; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt277

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2216 : epeakE 6011 2216 < (1 + (8 / 3) * (2 / 3) ^ 2216) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6011) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6011) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6011 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2215) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2216) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2217) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2216) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2216 {s : ℕ} (hs : 6011 ≤ s) :
    epeakE s 2216 < (1 + (8 / 3) * (2 / 3) ^ 2216) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2216

theorem dc_neg_of_ge_m2216 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2216)) / 16 + G / (64 * 3 ^ 2216))
        + epeakE s 2216)
    (hs : 6011 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2216

theorem threshold_m2217 : epeakE 6014 2217 < (1 + (8 / 3) * (2 / 3) ^ 2217) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6014) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6014) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6014 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2216) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2217) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2218) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2217) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2217 {s : ℕ} (hs : 6014 ≤ s) :
    epeakE s 2217 < (1 + (8 / 3) * (2 / 3) ^ 2217) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2217

theorem dc_neg_of_ge_m2217 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2217)) / 16 + G / (64 * 3 ^ 2217))
        + epeakE s 2217)
    (hs : 6014 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2217

theorem threshold_m2218 : epeakE 6017 2218 < (1 + (8 / 3) * (2 / 3) ^ 2218) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6017) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6017) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6017 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2217) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2218) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2219) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2218) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2218 {s : ℕ} (hs : 6017 ≤ s) :
    epeakE s 2218 < (1 + (8 / 3) * (2 / 3) ^ 2218) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2218

theorem dc_neg_of_ge_m2218 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2218)) / 16 + G / (64 * 3 ^ 2218))
        + epeakE s 2218)
    (hs : 6017 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2218

theorem threshold_m2219 : epeakE 6019 2219 < (1 + (8 / 3) * (2 / 3) ^ 2219) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6019) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6019) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6019 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2218) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2219) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2220) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2219) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2219 {s : ℕ} (hs : 6019 ≤ s) :
    epeakE s 2219 < (1 + (8 / 3) * (2 / 3) ^ 2219) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2219

theorem dc_neg_of_ge_m2219 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2219)) / 16 + G / (64 * 3 ^ 2219))
        + epeakE s 2219)
    (hs : 6019 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2219

theorem threshold_m2220 : epeakE 6022 2220 < (1 + (8 / 3) * (2 / 3) ^ 2220) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6022) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6022) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6022 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2219) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2220) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2221) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2220) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2220 {s : ℕ} (hs : 6022 ≤ s) :
    epeakE s 2220 < (1 + (8 / 3) * (2 / 3) ^ 2220) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2220

theorem dc_neg_of_ge_m2220 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2220)) / 16 + G / (64 * 3 ^ 2220))
        + epeakE s 2220)
    (hs : 6022 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2220

theorem threshold_m2221 : epeakE 6025 2221 < (1 + (8 / 3) * (2 / 3) ^ 2221) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6025) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6025) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6025 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2220) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2221) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2222) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2221) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2221 {s : ℕ} (hs : 6025 ≤ s) :
    epeakE s 2221 < (1 + (8 / 3) * (2 / 3) ^ 2221) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2221

theorem dc_neg_of_ge_m2221 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2221)) / 16 + G / (64 * 3 ^ 2221))
        + epeakE s 2221)
    (hs : 6025 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2221

theorem threshold_m2222 : epeakE 6027 2222 < (1 + (8 / 3) * (2 / 3) ^ 2222) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6027) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6027) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6027 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2221) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2222) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2223) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2222) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2222 {s : ℕ} (hs : 6027 ≤ s) :
    epeakE s 2222 < (1 + (8 / 3) * (2 / 3) ^ 2222) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2222

theorem dc_neg_of_ge_m2222 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2222)) / 16 + G / (64 * 3 ^ 2222))
        + epeakE s 2222)
    (hs : 6027 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2222

theorem threshold_m2223 : epeakE 6030 2223 < (1 + (8 / 3) * (2 / 3) ^ 2223) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6030) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6030) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6030 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2222) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2223) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2224) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2223) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2223 {s : ℕ} (hs : 6030 ≤ s) :
    epeakE s 2223 < (1 + (8 / 3) * (2 / 3) ^ 2223) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2223

theorem dc_neg_of_ge_m2223 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2223)) / 16 + G / (64 * 3 ^ 2223))
        + epeakE s 2223)
    (hs : 6030 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2223

end CollatzConjecture.EPeakDcThresholdsExt277
