import Collatz.Community.Ledger.EPeakDcThresholdsExt275

/- [lean-e] dc sign thresholds m=2256..2263 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext276-281 held/unlanded at claim time, imports landed Ext275 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt282

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2256 : epeakE 6120 2256 < (1 + (8 / 3) * (2 / 3) ^ 2256) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6120) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6120) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6120 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2255) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2256) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2257) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2256) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2256 {s : ℕ} (hs : 6120 ≤ s) :
    epeakE s 2256 < (1 + (8 / 3) * (2 / 3) ^ 2256) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2256

theorem dc_neg_of_ge_m2256 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2256)) / 16 + G / (64 * 3 ^ 2256))
        + epeakE s 2256)
    (hs : 6120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2256

theorem threshold_m2257 : epeakE 6122 2257 < (1 + (8 / 3) * (2 / 3) ^ 2257) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6122) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6122) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6122 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2256) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2257) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2258) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2257) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2257 {s : ℕ} (hs : 6122 ≤ s) :
    epeakE s 2257 < (1 + (8 / 3) * (2 / 3) ^ 2257) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2257

theorem dc_neg_of_ge_m2257 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2257)) / 16 + G / (64 * 3 ^ 2257))
        + epeakE s 2257)
    (hs : 6122 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2257

theorem threshold_m2258 : epeakE 6125 2258 < (1 + (8 / 3) * (2 / 3) ^ 2258) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6125) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6125) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6125 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2257) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2258) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2259) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2258) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2258 {s : ℕ} (hs : 6125 ≤ s) :
    epeakE s 2258 < (1 + (8 / 3) * (2 / 3) ^ 2258) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2258

theorem dc_neg_of_ge_m2258 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2258)) / 16 + G / (64 * 3 ^ 2258))
        + epeakE s 2258)
    (hs : 6125 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2258

theorem threshold_m2259 : epeakE 6128 2259 < (1 + (8 / 3) * (2 / 3) ^ 2259) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6128) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6128) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6128 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2258) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2259) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2260) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2259) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2259 {s : ℕ} (hs : 6128 ≤ s) :
    epeakE s 2259 < (1 + (8 / 3) * (2 / 3) ^ 2259) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2259

theorem dc_neg_of_ge_m2259 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2259)) / 16 + G / (64 * 3 ^ 2259))
        + epeakE s 2259)
    (hs : 6128 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2259

theorem threshold_m2260 : epeakE 6130 2260 < (1 + (8 / 3) * (2 / 3) ^ 2260) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6130) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6130) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6130 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2259) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2260) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2261) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2260) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2260 {s : ℕ} (hs : 6130 ≤ s) :
    epeakE s 2260 < (1 + (8 / 3) * (2 / 3) ^ 2260) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2260

theorem dc_neg_of_ge_m2260 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2260)) / 16 + G / (64 * 3 ^ 2260))
        + epeakE s 2260)
    (hs : 6130 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2260

theorem threshold_m2261 : epeakE 6133 2261 < (1 + (8 / 3) * (2 / 3) ^ 2261) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6133) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6133) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6133 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2260) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2261) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2262) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2261) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2261 {s : ℕ} (hs : 6133 ≤ s) :
    epeakE s 2261 < (1 + (8 / 3) * (2 / 3) ^ 2261) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2261

theorem dc_neg_of_ge_m2261 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2261)) / 16 + G / (64 * 3 ^ 2261))
        + epeakE s 2261)
    (hs : 6133 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2261

theorem threshold_m2262 : epeakE 6136 2262 < (1 + (8 / 3) * (2 / 3) ^ 2262) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6136) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6136) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6136 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2261) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2262) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2263) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2262) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2262 {s : ℕ} (hs : 6136 ≤ s) :
    epeakE s 2262 < (1 + (8 / 3) * (2 / 3) ^ 2262) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2262

theorem dc_neg_of_ge_m2262 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2262)) / 16 + G / (64 * 3 ^ 2262))
        + epeakE s 2262)
    (hs : 6136 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2262

theorem threshold_m2263 : epeakE 6139 2263 < (1 + (8 / 3) * (2 / 3) ^ 2263) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6139) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6139) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6139 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2262) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2263) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2264) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2263) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2263 {s : ℕ} (hs : 6139 ≤ s) :
    epeakE s 2263 < (1 + (8 / 3) * (2 / 3) ^ 2263) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2263

theorem dc_neg_of_ge_m2263 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2263)) / 16 + G / (64 * 3 ^ 2263))
        + epeakE s 2263)
    (hs : 6139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2263

end CollatzConjecture.EPeakDcThresholdsExt282
