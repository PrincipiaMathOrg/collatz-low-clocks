import Collatz.Community.Ledger.EPeakDcThresholdsExt46

/- [lean-e] dc sign thresholds m=384..391 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext46; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt48

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m384 : epeakE 1047 384 < (1 + (8 / 3) * (2 / 3) ^ 384) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1047) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1047) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1047 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 383) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 384) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 385) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 384) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m384 {s : ℕ} (hs : 1047 ≤ s) :
    epeakE s 384 < (1 + (8 / 3) * (2 / 3) ^ 384) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m384

theorem dc_neg_of_ge_m384 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 384)) / 16 + G / (64 * 3 ^ 384))
        + epeakE s 384)
    (hs : 1047 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m384

theorem threshold_m385 : epeakE 1050 385 < (1 + (8 / 3) * (2 / 3) ^ 385) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1050) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1050) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1050 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 384) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 385) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 386) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 385) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m385 {s : ℕ} (hs : 1050 ≤ s) :
    epeakE s 385 < (1 + (8 / 3) * (2 / 3) ^ 385) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m385

theorem dc_neg_of_ge_m385 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 385)) / 16 + G / (64 * 3 ^ 385))
        + epeakE s 385)
    (hs : 1050 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m385

theorem threshold_m386 : epeakE 1053 386 < (1 + (8 / 3) * (2 / 3) ^ 386) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1053) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1053) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1053 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 385) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 386) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 387) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 386) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m386 {s : ℕ} (hs : 1053 ≤ s) :
    epeakE s 386 < (1 + (8 / 3) * (2 / 3) ^ 386) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m386

theorem dc_neg_of_ge_m386 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 386)) / 16 + G / (64 * 3 ^ 386))
        + epeakE s 386)
    (hs : 1053 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m386

theorem threshold_m387 : epeakE 1055 387 < (1 + (8 / 3) * (2 / 3) ^ 387) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1055) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1055) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1055 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 386) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 387) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 388) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 387) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m387 {s : ℕ} (hs : 1055 ≤ s) :
    epeakE s 387 < (1 + (8 / 3) * (2 / 3) ^ 387) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m387

theorem dc_neg_of_ge_m387 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 387)) / 16 + G / (64 * 3 ^ 387))
        + epeakE s 387)
    (hs : 1055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m387

theorem threshold_m388 : epeakE 1058 388 < (1 + (8 / 3) * (2 / 3) ^ 388) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1058) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1058) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1058 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 387) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 388) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 389) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 388) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m388 {s : ℕ} (hs : 1058 ≤ s) :
    epeakE s 388 < (1 + (8 / 3) * (2 / 3) ^ 388) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m388

theorem dc_neg_of_ge_m388 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 388)) / 16 + G / (64 * 3 ^ 388))
        + epeakE s 388)
    (hs : 1058 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m388

theorem threshold_m389 : epeakE 1061 389 < (1 + (8 / 3) * (2 / 3) ^ 389) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1061) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1061) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1061 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 388) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 389) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 390) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 389) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m389 {s : ℕ} (hs : 1061 ≤ s) :
    epeakE s 389 < (1 + (8 / 3) * (2 / 3) ^ 389) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m389

theorem dc_neg_of_ge_m389 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 389)) / 16 + G / (64 * 3 ^ 389))
        + epeakE s 389)
    (hs : 1061 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m389

theorem threshold_m390 : epeakE 1064 390 < (1 + (8 / 3) * (2 / 3) ^ 390) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1064) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1064) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1064 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 389) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 390) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 391) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 390) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m390 {s : ℕ} (hs : 1064 ≤ s) :
    epeakE s 390 < (1 + (8 / 3) * (2 / 3) ^ 390) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m390

theorem dc_neg_of_ge_m390 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 390)) / 16 + G / (64 * 3 ^ 390))
        + epeakE s 390)
    (hs : 1064 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m390

theorem threshold_m391 : epeakE 1066 391 < (1 + (8 / 3) * (2 / 3) ^ 391) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1066) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1066) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1066 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 390) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 391) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 392) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 391) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m391 {s : ℕ} (hs : 1066 ≤ s) :
    epeakE s 391 < (1 + (8 / 3) * (2 / 3) ^ 391) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m391

theorem dc_neg_of_ge_m391 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 391)) / 16 + G / (64 * 3 ^ 391))
        + epeakE s 391)
    (hs : 1066 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m391

end CollatzConjecture.EPeakDcThresholdsExt48
