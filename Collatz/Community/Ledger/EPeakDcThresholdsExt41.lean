import Collatz.Community.Ledger.EPeakDcThresholdsExt39

/- [lean-e] dc sign thresholds m=328..335 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext39; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt41

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m328 : epeakE 896 328 < (1 + (8 / 3) * (2 / 3) ^ 328) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 896) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 896) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (896 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 327) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 328) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 329) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 328) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m328 {s : ℕ} (hs : 896 ≤ s) :
    epeakE s 328 < (1 + (8 / 3) * (2 / 3) ^ 328) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m328

theorem dc_neg_of_ge_m328 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 328)) / 16 + G / (64 * 3 ^ 328))
        + epeakE s 328)
    (hs : 896 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m328

theorem threshold_m329 : epeakE 898 329 < (1 + (8 / 3) * (2 / 3) ^ 329) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 898) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 898) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (898 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 328) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 329) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 330) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 329) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m329 {s : ℕ} (hs : 898 ≤ s) :
    epeakE s 329 < (1 + (8 / 3) * (2 / 3) ^ 329) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m329

theorem dc_neg_of_ge_m329 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 329)) / 16 + G / (64 * 3 ^ 329))
        + epeakE s 329)
    (hs : 898 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m329

theorem threshold_m330 : epeakE 901 330 < (1 + (8 / 3) * (2 / 3) ^ 330) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 901) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 901) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (901 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 329) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 330) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 331) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 330) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m330 {s : ℕ} (hs : 901 ≤ s) :
    epeakE s 330 < (1 + (8 / 3) * (2 / 3) ^ 330) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m330

theorem dc_neg_of_ge_m330 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 330)) / 16 + G / (64 * 3 ^ 330))
        + epeakE s 330)
    (hs : 901 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m330

theorem threshold_m331 : epeakE 904 331 < (1 + (8 / 3) * (2 / 3) ^ 331) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 904) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 904) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (904 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 330) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 331) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 332) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 331) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m331 {s : ℕ} (hs : 904 ≤ s) :
    epeakE s 331 < (1 + (8 / 3) * (2 / 3) ^ 331) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m331

theorem dc_neg_of_ge_m331 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 331)) / 16 + G / (64 * 3 ^ 331))
        + epeakE s 331)
    (hs : 904 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m331

theorem threshold_m332 : epeakE 906 332 < (1 + (8 / 3) * (2 / 3) ^ 332) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 906) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 906) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (906 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 331) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 332) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 333) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 332) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m332 {s : ℕ} (hs : 906 ≤ s) :
    epeakE s 332 < (1 + (8 / 3) * (2 / 3) ^ 332) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m332

theorem dc_neg_of_ge_m332 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 332)) / 16 + G / (64 * 3 ^ 332))
        + epeakE s 332)
    (hs : 906 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m332

theorem threshold_m333 : epeakE 909 333 < (1 + (8 / 3) * (2 / 3) ^ 333) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 909) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 909) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (909 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 332) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 333) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 334) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 333) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m333 {s : ℕ} (hs : 909 ≤ s) :
    epeakE s 333 < (1 + (8 / 3) * (2 / 3) ^ 333) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m333

theorem dc_neg_of_ge_m333 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 333)) / 16 + G / (64 * 3 ^ 333))
        + epeakE s 333)
    (hs : 909 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m333

theorem threshold_m334 : epeakE 912 334 < (1 + (8 / 3) * (2 / 3) ^ 334) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 912) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 912) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (912 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 333) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 334) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 335) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 334) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m334 {s : ℕ} (hs : 912 ≤ s) :
    epeakE s 334 < (1 + (8 / 3) * (2 / 3) ^ 334) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m334

theorem dc_neg_of_ge_m334 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 334)) / 16 + G / (64 * 3 ^ 334))
        + epeakE s 334)
    (hs : 912 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m334

theorem threshold_m335 : epeakE 915 335 < (1 + (8 / 3) * (2 / 3) ^ 335) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 915) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 915) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (915 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 334) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 335) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 336) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 335) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m335 {s : ℕ} (hs : 915 ≤ s) :
    epeakE s 335 < (1 + (8 / 3) * (2 / 3) ^ 335) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m335

theorem dc_neg_of_ge_m335 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 335)) / 16 + G / (64 * 3 ^ 335))
        + epeakE s 335)
    (hs : 915 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m335

end CollatzConjecture.EPeakDcThresholdsExt41
