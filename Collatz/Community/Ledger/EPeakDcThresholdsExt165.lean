import Collatz.Community.Ledger.EPeakDcThresholdsExt160

/- [lean-e] dc sign thresholds m=1320..1327 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt160; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt165

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1320 : epeakE 3583 1320 < (1 + (8 / 3) * (2 / 3) ^ 1320) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3583) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3583) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3583 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1319) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1320) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1321) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1320) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1320 {s : ℕ} (hs : 3583 ≤ s) :
    epeakE s 1320 < (1 + (8 / 3) * (2 / 3) ^ 1320) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1320

theorem dc_neg_of_ge_m1320 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1320)) / 16 + G / (64 * 3 ^ 1320))
        + epeakE s 1320)
    (hs : 3583 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1320

theorem threshold_m1321 : epeakE 3586 1321 < (1 + (8 / 3) * (2 / 3) ^ 1321) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3586) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3586) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3586 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1320) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1321) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1322) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1321) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1321 {s : ℕ} (hs : 3586 ≤ s) :
    epeakE s 1321 < (1 + (8 / 3) * (2 / 3) ^ 1321) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1321

theorem dc_neg_of_ge_m1321 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1321)) / 16 + G / (64 * 3 ^ 1321))
        + epeakE s 1321)
    (hs : 3586 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1321

theorem threshold_m1322 : epeakE 3589 1322 < (1 + (8 / 3) * (2 / 3) ^ 1322) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3589) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3589) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3589 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1321) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1322) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1323) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1322) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1322 {s : ℕ} (hs : 3589 ≤ s) :
    epeakE s 1322 < (1 + (8 / 3) * (2 / 3) ^ 1322) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1322

theorem dc_neg_of_ge_m1322 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1322)) / 16 + G / (64 * 3 ^ 1322))
        + epeakE s 1322)
    (hs : 3589 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1322

theorem threshold_m1323 : epeakE 3592 1323 < (1 + (8 / 3) * (2 / 3) ^ 1323) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3592) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3592) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3592 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1322) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1323) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1324) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1323) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1323 {s : ℕ} (hs : 3592 ≤ s) :
    epeakE s 1323 < (1 + (8 / 3) * (2 / 3) ^ 1323) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1323

theorem dc_neg_of_ge_m1323 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1323)) / 16 + G / (64 * 3 ^ 1323))
        + epeakE s 1323)
    (hs : 3592 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1323

theorem threshold_m1324 : epeakE 3594 1324 < (1 + (8 / 3) * (2 / 3) ^ 1324) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3594) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3594) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3594 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1323) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1324) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1325) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1324) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1324 {s : ℕ} (hs : 3594 ≤ s) :
    epeakE s 1324 < (1 + (8 / 3) * (2 / 3) ^ 1324) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1324

theorem dc_neg_of_ge_m1324 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1324)) / 16 + G / (64 * 3 ^ 1324))
        + epeakE s 1324)
    (hs : 3594 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1324

theorem threshold_m1325 : epeakE 3597 1325 < (1 + (8 / 3) * (2 / 3) ^ 1325) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3597) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3597) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3597 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1324) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1325) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1326) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1325) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1325 {s : ℕ} (hs : 3597 ≤ s) :
    epeakE s 1325 < (1 + (8 / 3) * (2 / 3) ^ 1325) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1325

theorem dc_neg_of_ge_m1325 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1325)) / 16 + G / (64 * 3 ^ 1325))
        + epeakE s 1325)
    (hs : 3597 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1325

theorem threshold_m1326 : epeakE 3600 1326 < (1 + (8 / 3) * (2 / 3) ^ 1326) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3600) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3600) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3600 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1325) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1326) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1327) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1326) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1326 {s : ℕ} (hs : 3600 ≤ s) :
    epeakE s 1326 < (1 + (8 / 3) * (2 / 3) ^ 1326) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1326

theorem dc_neg_of_ge_m1326 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1326)) / 16 + G / (64 * 3 ^ 1326))
        + epeakE s 1326)
    (hs : 3600 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1326

theorem threshold_m1327 : epeakE 3602 1327 < (1 + (8 / 3) * (2 / 3) ^ 1327) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3602) = ((108 / 125 : ℝ) ^ 128) ^ 28 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3602) = ((2 / 3 : ℝ) ^ 128) ^ 28 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3602 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1326) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1327) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1328) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1327) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1327 {s : ℕ} (hs : 3602 ≤ s) :
    epeakE s 1327 < (1 + (8 / 3) * (2 / 3) ^ 1327) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1327

theorem dc_neg_of_ge_m1327 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1327)) / 16 + G / (64 * 3 ^ 1327))
        + epeakE s 1327)
    (hs : 3602 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1327

end CollatzConjecture.EPeakDcThresholdsExt165
