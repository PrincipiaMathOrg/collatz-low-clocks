import Collatz.Community.Ledger.EPeakDcThresholdsExt273

-- dc thresholds, importing landed Ext273. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt283

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2264 : epeakE 6141 2264 < (1 + (8 / 3) * (2 / 3) ^ 2264) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6141) = ((((108 / 125 : ℝ))) ^ 128) ^ 47 * (((108 / 125 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6141) = ((((2 / 3 : ℝ))) ^ 128) ^ 47 * (((2 / 3 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6141 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2263) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2264) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2265) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2264) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2264 {s : ℕ} (hs : 6141 ≤ s) :
    epeakE s 2264 < (1 + (8 / 3) * (2 / 3) ^ 2264) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2264
theorem dc_neg_of_ge_m2264 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2264)) / 16 + G / (64 * 3 ^ 2264)) + epeakE s 2264)
    (hs : 6141 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2264


theorem threshold_m2265 : epeakE 6144 2265 < (1 + (8 / 3) * (2 / 3) ^ 2265) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6144) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6144) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6144 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2264) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2265) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2266) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2265) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2265 {s : ℕ} (hs : 6144 ≤ s) :
    epeakE s 2265 < (1 + (8 / 3) * (2 / 3) ^ 2265) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2265
theorem dc_neg_of_ge_m2265 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2265)) / 16 + G / (64 * 3 ^ 2265)) + epeakE s 2265)
    (hs : 6144 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2265


theorem threshold_m2266 : epeakE 6147 2266 < (1 + (8 / 3) * (2 / 3) ^ 2266) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6147) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6147) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6147 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2265) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2266) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2267) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2266) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2266 {s : ℕ} (hs : 6147 ≤ s) :
    epeakE s 2266 < (1 + (8 / 3) * (2 / 3) ^ 2266) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2266
theorem dc_neg_of_ge_m2266 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2266)) / 16 + G / (64 * 3 ^ 2266)) + epeakE s 2266)
    (hs : 6147 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2266


theorem threshold_m2267 : epeakE 6149 2267 < (1 + (8 / 3) * (2 / 3) ^ 2267) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6149) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6149) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6149 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2266) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2267) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2268) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2267) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2267 {s : ℕ} (hs : 6149 ≤ s) :
    epeakE s 2267 < (1 + (8 / 3) * (2 / 3) ^ 2267) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2267
theorem dc_neg_of_ge_m2267 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2267)) / 16 + G / (64 * 3 ^ 2267)) + epeakE s 2267)
    (hs : 6149 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2267


theorem threshold_m2268 : epeakE 6152 2268 < (1 + (8 / 3) * (2 / 3) ^ 2268) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6152) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6152) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6152 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2267) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2268) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2269) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2268) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2268 {s : ℕ} (hs : 6152 ≤ s) :
    epeakE s 2268 < (1 + (8 / 3) * (2 / 3) ^ 2268) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2268
theorem dc_neg_of_ge_m2268 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2268)) / 16 + G / (64 * 3 ^ 2268)) + epeakE s 2268)
    (hs : 6152 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2268


theorem threshold_m2269 : epeakE 6155 2269 < (1 + (8 / 3) * (2 / 3) ^ 2269) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6155) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6155) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6155 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2268) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2269) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2270) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2269) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2269 {s : ℕ} (hs : 6155 ≤ s) :
    epeakE s 2269 < (1 + (8 / 3) * (2 / 3) ^ 2269) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2269
theorem dc_neg_of_ge_m2269 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2269)) / 16 + G / (64 * 3 ^ 2269)) + epeakE s 2269)
    (hs : 6155 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2269


theorem threshold_m2270 : epeakE 6157 2270 < (1 + (8 / 3) * (2 / 3) ^ 2270) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6157) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6157) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6157 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2269) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2270) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2271) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2270) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2270 {s : ℕ} (hs : 6157 ≤ s) :
    epeakE s 2270 < (1 + (8 / 3) * (2 / 3) ^ 2270) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2270
theorem dc_neg_of_ge_m2270 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2270)) / 16 + G / (64 * 3 ^ 2270)) + epeakE s 2270)
    (hs : 6157 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2270


theorem threshold_m2271 : epeakE 6160 2271 < (1 + (8 / 3) * (2 / 3) ^ 2271) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6160) = ((((108 / 125 : ℝ))) ^ 128) ^ 48 * (((108 / 125 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6160) = ((((2 / 3 : ℝ))) ^ 128) ^ 48 * (((2 / 3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6160 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2270) = ((((2 : ℝ))) ^ 128) ^ 17 * (((2 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2271) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2272) = ((((3 : ℝ))) ^ 128) ^ 17 * (((3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2271) = ((((2 / 3 : ℝ))) ^ 128) ^ 17 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2271 {s : ℕ} (hs : 6160 ≤ s) :
    epeakE s 2271 < (1 + (8 / 3) * (2 / 3) ^ 2271) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2271
theorem dc_neg_of_ge_m2271 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2271)) / 16 + G / (64 * 3 ^ 2271)) + epeakE s 2271)
    (hs : 6160 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2271


end CollatzConjecture.EPeakDcThresholdsExt283
