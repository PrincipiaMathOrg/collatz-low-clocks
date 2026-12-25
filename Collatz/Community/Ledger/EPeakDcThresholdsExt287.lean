import Collatz.Community.Ledger.EPeakDcThresholdsExt279

/- [lean-e] dc sign thresholds m=2296..2303 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt279; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt287

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2296 : epeakE 6228 2296 < (1 + (8 / 3) * (2 / 3) ^ 2296) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6228) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6228) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6228 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2295) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2296) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2297) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2296) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2296 {s : ℕ} (hs : 6228 ≤ s) :
    epeakE s 2296 < (1 + (8 / 3) * (2 / 3) ^ 2296) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2296

theorem dc_neg_of_ge_m2296 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2296)) / 16 + G / (64 * 3 ^ 2296))
        + epeakE s 2296)
    (hs : 6228 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2296

theorem threshold_m2297 : epeakE 6231 2297 < (1 + (8 / 3) * (2 / 3) ^ 2297) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6231) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6231) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6231 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2296) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2297) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2298) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2297) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2297 {s : ℕ} (hs : 6231 ≤ s) :
    epeakE s 2297 < (1 + (8 / 3) * (2 / 3) ^ 2297) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2297

theorem dc_neg_of_ge_m2297 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2297)) / 16 + G / (64 * 3 ^ 2297))
        + epeakE s 2297)
    (hs : 6231 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2297

theorem threshold_m2298 : epeakE 6233 2298 < (1 + (8 / 3) * (2 / 3) ^ 2298) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6233) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6233) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6233 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2297) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2298) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2299) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2298) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2298 {s : ℕ} (hs : 6233 ≤ s) :
    epeakE s 2298 < (1 + (8 / 3) * (2 / 3) ^ 2298) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2298

theorem dc_neg_of_ge_m2298 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2298)) / 16 + G / (64 * 3 ^ 2298))
        + epeakE s 2298)
    (hs : 6233 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2298

theorem threshold_m2299 : epeakE 6236 2299 < (1 + (8 / 3) * (2 / 3) ^ 2299) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6236) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6236) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6236 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2298) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2299) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2300) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2299) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2299 {s : ℕ} (hs : 6236 ≤ s) :
    epeakE s 2299 < (1 + (8 / 3) * (2 / 3) ^ 2299) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2299

theorem dc_neg_of_ge_m2299 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2299)) / 16 + G / (64 * 3 ^ 2299))
        + epeakE s 2299)
    (hs : 6236 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2299

theorem threshold_m2300 : epeakE 6239 2300 < (1 + (8 / 3) * (2 / 3) ^ 2300) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6239) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6239) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6239 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2299) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2300) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2301) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2300) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2300 {s : ℕ} (hs : 6239 ≤ s) :
    epeakE s 2300 < (1 + (8 / 3) * (2 / 3) ^ 2300) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2300

theorem dc_neg_of_ge_m2300 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2300)) / 16 + G / (64 * 3 ^ 2300))
        + epeakE s 2300)
    (hs : 6239 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2300

theorem threshold_m2301 : epeakE 6241 2301 < (1 + (8 / 3) * (2 / 3) ^ 2301) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6241) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6241) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6241 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2300) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2301) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2302) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2301) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2301 {s : ℕ} (hs : 6241 ≤ s) :
    epeakE s 2301 < (1 + (8 / 3) * (2 / 3) ^ 2301) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2301

theorem dc_neg_of_ge_m2301 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2301)) / 16 + G / (64 * 3 ^ 2301))
        + epeakE s 2301)
    (hs : 6241 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2301

theorem threshold_m2302 : epeakE 6244 2302 < (1 + (8 / 3) * (2 / 3) ^ 2302) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6244) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6244) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6244 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2301) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2302) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2303) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2302) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2302 {s : ℕ} (hs : 6244 ≤ s) :
    epeakE s 2302 < (1 + (8 / 3) * (2 / 3) ^ 2302) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2302

theorem dc_neg_of_ge_m2302 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2302)) / 16 + G / (64 * 3 ^ 2302))
        + epeakE s 2302)
    (hs : 6244 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2302

theorem threshold_m2303 : epeakE 6247 2303 < (1 + (8 / 3) * (2 / 3) ^ 2303) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6247) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6247) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6247 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2302) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2303) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2304) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2303) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2303 {s : ℕ} (hs : 6247 ≤ s) :
    epeakE s 2303 < (1 + (8 / 3) * (2 / 3) ^ 2303) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2303

theorem dc_neg_of_ge_m2303 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2303)) / 16 + G / (64 * 3 ^ 2303))
        + epeakE s 2303)
    (hs : 6247 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2303

end CollatzConjecture.EPeakDcThresholdsExt287
