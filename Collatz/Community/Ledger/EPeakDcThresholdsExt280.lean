import Collatz.Community.Ledger.EPeakDcThresholdsExt271

/- [lean-e] dc sign thresholds m=2240..2247 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt271; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt280

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2240 : epeakE 6076 2240 < (1 + (8 / 3) * (2 / 3) ^ 2240) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6076) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6076) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6076 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2239) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2240) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2241) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2240) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2240 {s : ℕ} (hs : 6076 ≤ s) :
    epeakE s 2240 < (1 + (8 / 3) * (2 / 3) ^ 2240) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2240

theorem dc_neg_of_ge_m2240 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2240)) / 16 + G / (64 * 3 ^ 2240))
        + epeakE s 2240)
    (hs : 6076 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2240

theorem threshold_m2241 : epeakE 6079 2241 < (1 + (8 / 3) * (2 / 3) ^ 2241) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6079) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6079) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6079 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2240) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2241) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2242) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2241) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2241 {s : ℕ} (hs : 6079 ≤ s) :
    epeakE s 2241 < (1 + (8 / 3) * (2 / 3) ^ 2241) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2241

theorem dc_neg_of_ge_m2241 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2241)) / 16 + G / (64 * 3 ^ 2241))
        + epeakE s 2241)
    (hs : 6079 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2241

theorem threshold_m2242 : epeakE 6082 2242 < (1 + (8 / 3) * (2 / 3) ^ 2242) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6082) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6082) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6082 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2241) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2242) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2243) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2242) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2242 {s : ℕ} (hs : 6082 ≤ s) :
    epeakE s 2242 < (1 + (8 / 3) * (2 / 3) ^ 2242) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2242

theorem dc_neg_of_ge_m2242 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2242)) / 16 + G / (64 * 3 ^ 2242))
        + epeakE s 2242)
    (hs : 6082 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2242

theorem threshold_m2243 : epeakE 6084 2243 < (1 + (8 / 3) * (2 / 3) ^ 2243) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6084) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6084) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6084 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2242) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2243) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2244) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2243) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2243 {s : ℕ} (hs : 6084 ≤ s) :
    epeakE s 2243 < (1 + (8 / 3) * (2 / 3) ^ 2243) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2243

theorem dc_neg_of_ge_m2243 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2243)) / 16 + G / (64 * 3 ^ 2243))
        + epeakE s 2243)
    (hs : 6084 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2243

theorem threshold_m2244 : epeakE 6087 2244 < (1 + (8 / 3) * (2 / 3) ^ 2244) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6087) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6087) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6087 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2243) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2244) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2245) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2244) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2244 {s : ℕ} (hs : 6087 ≤ s) :
    epeakE s 2244 < (1 + (8 / 3) * (2 / 3) ^ 2244) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2244

theorem dc_neg_of_ge_m2244 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2244)) / 16 + G / (64 * 3 ^ 2244))
        + epeakE s 2244)
    (hs : 6087 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2244

theorem threshold_m2245 : epeakE 6090 2245 < (1 + (8 / 3) * (2 / 3) ^ 2245) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6090) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6090) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6090 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2244) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2245) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2246) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2245) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2245 {s : ℕ} (hs : 6090 ≤ s) :
    epeakE s 2245 < (1 + (8 / 3) * (2 / 3) ^ 2245) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2245

theorem dc_neg_of_ge_m2245 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2245)) / 16 + G / (64 * 3 ^ 2245))
        + epeakE s 2245)
    (hs : 6090 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2245

theorem threshold_m2246 : epeakE 6092 2246 < (1 + (8 / 3) * (2 / 3) ^ 2246) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6092) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6092) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6092 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2245) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2246) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2247) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2246) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2246 {s : ℕ} (hs : 6092 ≤ s) :
    epeakE s 2246 < (1 + (8 / 3) * (2 / 3) ^ 2246) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2246

theorem dc_neg_of_ge_m2246 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2246)) / 16 + G / (64 * 3 ^ 2246))
        + epeakE s 2246)
    (hs : 6092 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2246

theorem threshold_m2247 : epeakE 6095 2247 < (1 + (8 / 3) * (2 / 3) ^ 2247) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6095) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6095) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6095 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2246) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2247) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2248) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2247) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2247 {s : ℕ} (hs : 6095 ≤ s) :
    epeakE s 2247 < (1 + (8 / 3) * (2 / 3) ^ 2247) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2247

theorem dc_neg_of_ge_m2247 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2247)) / 16 + G / (64 * 3 ^ 2247))
        + epeakE s 2247)
    (hs : 6095 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2247

end CollatzConjecture.EPeakDcThresholdsExt280
