import Collatz.Community.Ledger.EPeakDcThresholdsExt282

/- [lean-e] dc sign thresholds m=2320..2327 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext283-289 held/unlanded at claim time, imports landed Ext282 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt290

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2320 : epeakE 6293 2320 < (1 + (8 / 3) * (2 / 3) ^ 2320) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6293) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6293) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6293 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2319) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2320) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2321) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2320) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2320 {s : ℕ} (hs : 6293 ≤ s) :
    epeakE s 2320 < (1 + (8 / 3) * (2 / 3) ^ 2320) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2320

theorem dc_neg_of_ge_m2320 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2320)) / 16 + G / (64 * 3 ^ 2320))
        + epeakE s 2320)
    (hs : 6293 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2320

theorem threshold_m2321 : epeakE 6296 2321 < (1 + (8 / 3) * (2 / 3) ^ 2321) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6296) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6296) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6296 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2320) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2321) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2322) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2321) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2321 {s : ℕ} (hs : 6296 ≤ s) :
    epeakE s 2321 < (1 + (8 / 3) * (2 / 3) ^ 2321) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2321

theorem dc_neg_of_ge_m2321 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2321)) / 16 + G / (64 * 3 ^ 2321))
        + epeakE s 2321)
    (hs : 6296 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2321

theorem threshold_m2322 : epeakE 6298 2322 < (1 + (8 / 3) * (2 / 3) ^ 2322) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6298) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6298) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6298 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2321) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2322) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2323) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2322) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2322 {s : ℕ} (hs : 6298 ≤ s) :
    epeakE s 2322 < (1 + (8 / 3) * (2 / 3) ^ 2322) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2322

theorem dc_neg_of_ge_m2322 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2322)) / 16 + G / (64 * 3 ^ 2322))
        + epeakE s 2322)
    (hs : 6298 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2322

theorem threshold_m2323 : epeakE 6301 2323 < (1 + (8 / 3) * (2 / 3) ^ 2323) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6301) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6301) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6301 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2322) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2323) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2324) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2323) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2323 {s : ℕ} (hs : 6301 ≤ s) :
    epeakE s 2323 < (1 + (8 / 3) * (2 / 3) ^ 2323) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2323

theorem dc_neg_of_ge_m2323 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2323)) / 16 + G / (64 * 3 ^ 2323))
        + epeakE s 2323)
    (hs : 6301 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2323

theorem threshold_m2324 : epeakE 6304 2324 < (1 + (8 / 3) * (2 / 3) ^ 2324) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6304) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6304) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6304 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2323) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2324) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2325) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2324) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2324 {s : ℕ} (hs : 6304 ≤ s) :
    epeakE s 2324 < (1 + (8 / 3) * (2 / 3) ^ 2324) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2324

theorem dc_neg_of_ge_m2324 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2324)) / 16 + G / (64 * 3 ^ 2324))
        + epeakE s 2324)
    (hs : 6304 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2324

theorem threshold_m2325 : epeakE 6307 2325 < (1 + (8 / 3) * (2 / 3) ^ 2325) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6307) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6307) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6307 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2324) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2325) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2326) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2325) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2325 {s : ℕ} (hs : 6307 ≤ s) :
    epeakE s 2325 < (1 + (8 / 3) * (2 / 3) ^ 2325) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2325

theorem dc_neg_of_ge_m2325 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2325)) / 16 + G / (64 * 3 ^ 2325))
        + epeakE s 2325)
    (hs : 6307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2325

theorem threshold_m2326 : epeakE 6309 2326 < (1 + (8 / 3) * (2 / 3) ^ 2326) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6309) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6309) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6309 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2325) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2326) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2327) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2326) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2326 {s : ℕ} (hs : 6309 ≤ s) :
    epeakE s 2326 < (1 + (8 / 3) * (2 / 3) ^ 2326) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2326

theorem dc_neg_of_ge_m2326 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2326)) / 16 + G / (64 * 3 ^ 2326))
        + epeakE s 2326)
    (hs : 6309 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2326

theorem threshold_m2327 : epeakE 6312 2327 < (1 + (8 / 3) * (2 / 3) ^ 2327) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6312) = ((108 / 125 : ℝ) ^ 128) ^ 49 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6312) = ((2 / 3 : ℝ) ^ 128) ^ 49 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6312 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2326) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2327) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2328) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2327) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2327 {s : ℕ} (hs : 6312 ≤ s) :
    epeakE s 2327 < (1 + (8 / 3) * (2 / 3) ^ 2327) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2327

theorem dc_neg_of_ge_m2327 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2327)) / 16 + G / (64 * 3 ^ 2327))
        + epeakE s 2327)
    (hs : 6312 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2327

end CollatzConjecture.EPeakDcThresholdsExt290
