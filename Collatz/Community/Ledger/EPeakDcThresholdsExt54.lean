import Collatz.Community.Ledger.EPeakDcThresholdsExt52

/- [lean-e] dc sign thresholds m=432..439 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext52 (Ext53 held unlanded; precedent); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt54

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m432 : epeakE 1177 432 < (1 + (8 / 3) * (2 / 3) ^ 432) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1177) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1177) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1177 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 431) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 432) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 433) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 432) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m432 {s : ℕ} (hs : 1177 ≤ s) :
    epeakE s 432 < (1 + (8 / 3) * (2 / 3) ^ 432) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m432

theorem dc_neg_of_ge_m432 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 432)) / 16 + G / (64 * 3 ^ 432))
        + epeakE s 432)
    (hs : 1177 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m432

theorem threshold_m433 : epeakE 1180 433 < (1 + (8 / 3) * (2 / 3) ^ 433) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1180) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1180) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1180 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 432) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 433) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 434) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 433) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m433 {s : ℕ} (hs : 1180 ≤ s) :
    epeakE s 433 < (1 + (8 / 3) * (2 / 3) ^ 433) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m433

theorem dc_neg_of_ge_m433 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 433)) / 16 + G / (64 * 3 ^ 433))
        + epeakE s 433)
    (hs : 1180 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m433

theorem threshold_m434 : epeakE 1183 434 < (1 + (8 / 3) * (2 / 3) ^ 434) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1183) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1183) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1183 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 433) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 434) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 435) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 434) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m434 {s : ℕ} (hs : 1183 ≤ s) :
    epeakE s 434 < (1 + (8 / 3) * (2 / 3) ^ 434) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m434

theorem dc_neg_of_ge_m434 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 434)) / 16 + G / (64 * 3 ^ 434))
        + epeakE s 434)
    (hs : 1183 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m434

theorem threshold_m435 : epeakE 1186 435 < (1 + (8 / 3) * (2 / 3) ^ 435) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1186) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1186) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1186 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 434) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 435) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 436) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 435) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m435 {s : ℕ} (hs : 1186 ≤ s) :
    epeakE s 435 < (1 + (8 / 3) * (2 / 3) ^ 435) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m435

theorem dc_neg_of_ge_m435 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 435)) / 16 + G / (64 * 3 ^ 435))
        + epeakE s 435)
    (hs : 1186 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m435

theorem threshold_m436 : epeakE 1188 436 < (1 + (8 / 3) * (2 / 3) ^ 436) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1188) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1188) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1188 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 435) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 436) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 437) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 436) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m436 {s : ℕ} (hs : 1188 ≤ s) :
    epeakE s 436 < (1 + (8 / 3) * (2 / 3) ^ 436) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m436

theorem dc_neg_of_ge_m436 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 436)) / 16 + G / (64 * 3 ^ 436))
        + epeakE s 436)
    (hs : 1188 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m436

theorem threshold_m437 : epeakE 1191 437 < (1 + (8 / 3) * (2 / 3) ^ 437) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1191) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1191) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1191 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 436) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 437) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 438) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 437) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m437 {s : ℕ} (hs : 1191 ≤ s) :
    epeakE s 437 < (1 + (8 / 3) * (2 / 3) ^ 437) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m437

theorem dc_neg_of_ge_m437 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 437)) / 16 + G / (64 * 3 ^ 437))
        + epeakE s 437)
    (hs : 1191 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m437

theorem threshold_m438 : epeakE 1194 438 < (1 + (8 / 3) * (2 / 3) ^ 438) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1194) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1194) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1194 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 437) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 438) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 439) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 438) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m438 {s : ℕ} (hs : 1194 ≤ s) :
    epeakE s 438 < (1 + (8 / 3) * (2 / 3) ^ 438) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m438

theorem dc_neg_of_ge_m438 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 438)) / 16 + G / (64 * 3 ^ 438))
        + epeakE s 438)
    (hs : 1194 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m438

theorem threshold_m439 : epeakE 1196 439 < (1 + (8 / 3) * (2 / 3) ^ 439) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1196) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1196) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1196 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 438) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 439) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 440) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 439) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m439 {s : ℕ} (hs : 1196 ≤ s) :
    epeakE s 439 < (1 + (8 / 3) * (2 / 3) ^ 439) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m439

theorem dc_neg_of_ge_m439 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 439)) / 16 + G / (64 * 3 ^ 439))
        + epeakE s 439)
    (hs : 1196 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m439

end CollatzConjecture.EPeakDcThresholdsExt54
