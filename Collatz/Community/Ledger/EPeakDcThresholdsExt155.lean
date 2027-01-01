import Collatz.Community.Ledger.EPeakDcThresholdsExt147

/- [lean-e] dc sign thresholds m=1240..1247 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext148-154 held unlanded at claim time, imports landed Ext147 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt155

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1240 : epeakE 3367 1240 < (1 + (8 / 3) * (2 / 3) ^ 1240) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3367) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3367) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3367 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1239) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1240) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1241) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1240) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1240 {s : ℕ} (hs : 3367 ≤ s) :
    epeakE s 1240 < (1 + (8 / 3) * (2 / 3) ^ 1240) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1240

theorem dc_neg_of_ge_m1240 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1240)) / 16 + G / (64 * 3 ^ 1240))
        + epeakE s 1240)
    (hs : 3367 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1240

theorem threshold_m1241 : epeakE 3369 1241 < (1 + (8 / 3) * (2 / 3) ^ 1241) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3369) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3369) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3369 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1240) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1241) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1242) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1241) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1241 {s : ℕ} (hs : 3369 ≤ s) :
    epeakE s 1241 < (1 + (8 / 3) * (2 / 3) ^ 1241) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1241

theorem dc_neg_of_ge_m1241 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1241)) / 16 + G / (64 * 3 ^ 1241))
        + epeakE s 1241)
    (hs : 3369 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1241

theorem threshold_m1242 : epeakE 3372 1242 < (1 + (8 / 3) * (2 / 3) ^ 1242) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3372) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3372) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3372 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1241) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1242) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1243) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1242) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1242 {s : ℕ} (hs : 3372 ≤ s) :
    epeakE s 1242 < (1 + (8 / 3) * (2 / 3) ^ 1242) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1242

theorem dc_neg_of_ge_m1242 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1242)) / 16 + G / (64 * 3 ^ 1242))
        + epeakE s 1242)
    (hs : 3372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1242

theorem threshold_m1243 : epeakE 3375 1243 < (1 + (8 / 3) * (2 / 3) ^ 1243) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3375) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3375) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3375 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1242) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1243) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1244) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1243) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1243 {s : ℕ} (hs : 3375 ≤ s) :
    epeakE s 1243 < (1 + (8 / 3) * (2 / 3) ^ 1243) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1243

theorem dc_neg_of_ge_m1243 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1243)) / 16 + G / (64 * 3 ^ 1243))
        + epeakE s 1243)
    (hs : 3375 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1243

theorem threshold_m1244 : epeakE 3378 1244 < (1 + (8 / 3) * (2 / 3) ^ 1244) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3378) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3378) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3378 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1243) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1244) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1245) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1244) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1244 {s : ℕ} (hs : 3378 ≤ s) :
    epeakE s 1244 < (1 + (8 / 3) * (2 / 3) ^ 1244) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1244

theorem dc_neg_of_ge_m1244 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1244)) / 16 + G / (64 * 3 ^ 1244))
        + epeakE s 1244)
    (hs : 3378 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1244

theorem threshold_m1245 : epeakE 3380 1245 < (1 + (8 / 3) * (2 / 3) ^ 1245) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3380) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3380) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3380 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1244) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1245) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1246) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1245) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1245 {s : ℕ} (hs : 3380 ≤ s) :
    epeakE s 1245 < (1 + (8 / 3) * (2 / 3) ^ 1245) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1245

theorem dc_neg_of_ge_m1245 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1245)) / 16 + G / (64 * 3 ^ 1245))
        + epeakE s 1245)
    (hs : 3380 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1245

theorem threshold_m1246 : epeakE 3383 1246 < (1 + (8 / 3) * (2 / 3) ^ 1246) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3383) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3383) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3383 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1245) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1246) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1247) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1246) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1246 {s : ℕ} (hs : 3383 ≤ s) :
    epeakE s 1246 < (1 + (8 / 3) * (2 / 3) ^ 1246) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1246

theorem dc_neg_of_ge_m1246 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1246)) / 16 + G / (64 * 3 ^ 1246))
        + epeakE s 1246)
    (hs : 3383 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1246

theorem threshold_m1247 : epeakE 3386 1247 < (1 + (8 / 3) * (2 / 3) ^ 1247) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3386) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3386) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3386 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1246) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1247) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1248) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1247) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1247 {s : ℕ} (hs : 3386 ≤ s) :
    epeakE s 1247 < (1 + (8 / 3) * (2 / 3) ^ 1247) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1247

theorem dc_neg_of_ge_m1247 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1247)) / 16 + G / (64 * 3 ^ 1247))
        + epeakE s 1247)
    (hs : 3386 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1247

end CollatzConjecture.EPeakDcThresholdsExt155
