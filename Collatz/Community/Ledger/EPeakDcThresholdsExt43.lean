import Collatz.Community.Ledger.EPeakDcThresholdsExt42

/- [lean-e] dc sign thresholds m=344..351 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext42; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt43

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m344 : epeakE 939 344 < (1 + (8 / 3) * (2 / 3) ^ 344) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 939) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 939) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (939 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 343) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 344) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 345) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 344) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m344 {s : ℕ} (hs : 939 ≤ s) :
    epeakE s 344 < (1 + (8 / 3) * (2 / 3) ^ 344) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m344

theorem dc_neg_of_ge_m344 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 344)) / 16 + G / (64 * 3 ^ 344))
        + epeakE s 344)
    (hs : 939 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m344

theorem threshold_m345 : epeakE 942 345 < (1 + (8 / 3) * (2 / 3) ^ 345) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 942) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 942) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (942 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 344) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 345) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 346) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 345) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m345 {s : ℕ} (hs : 942 ≤ s) :
    epeakE s 345 < (1 + (8 / 3) * (2 / 3) ^ 345) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m345

theorem dc_neg_of_ge_m345 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 345)) / 16 + G / (64 * 3 ^ 345))
        + epeakE s 345)
    (hs : 942 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m345

theorem threshold_m346 : epeakE 944 346 < (1 + (8 / 3) * (2 / 3) ^ 346) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 944) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 944) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (944 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 345) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 346) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 347) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 346) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m346 {s : ℕ} (hs : 944 ≤ s) :
    epeakE s 346 < (1 + (8 / 3) * (2 / 3) ^ 346) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m346

theorem dc_neg_of_ge_m346 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 346)) / 16 + G / (64 * 3 ^ 346))
        + epeakE s 346)
    (hs : 944 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m346

theorem threshold_m347 : epeakE 947 347 < (1 + (8 / 3) * (2 / 3) ^ 347) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 947) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 947) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (947 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 346) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 347) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 348) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 347) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m347 {s : ℕ} (hs : 947 ≤ s) :
    epeakE s 347 < (1 + (8 / 3) * (2 / 3) ^ 347) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m347

theorem dc_neg_of_ge_m347 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 347)) / 16 + G / (64 * 3 ^ 347))
        + epeakE s 347)
    (hs : 947 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m347

theorem threshold_m348 : epeakE 950 348 < (1 + (8 / 3) * (2 / 3) ^ 348) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 950) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 950) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (950 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 347) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 348) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 349) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 348) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m348 {s : ℕ} (hs : 950 ≤ s) :
    epeakE s 348 < (1 + (8 / 3) * (2 / 3) ^ 348) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m348

theorem dc_neg_of_ge_m348 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 348)) / 16 + G / (64 * 3 ^ 348))
        + epeakE s 348)
    (hs : 950 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m348

theorem threshold_m349 : epeakE 953 349 < (1 + (8 / 3) * (2 / 3) ^ 349) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 953) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 953) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (953 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 348) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 349) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 350) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 349) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m349 {s : ℕ} (hs : 953 ≤ s) :
    epeakE s 349 < (1 + (8 / 3) * (2 / 3) ^ 349) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m349

theorem dc_neg_of_ge_m349 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 349)) / 16 + G / (64 * 3 ^ 349))
        + epeakE s 349)
    (hs : 953 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m349

theorem threshold_m350 : epeakE 955 350 < (1 + (8 / 3) * (2 / 3) ^ 350) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 955) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 955) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (955 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 349) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 350) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 351) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 350) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m350 {s : ℕ} (hs : 955 ≤ s) :
    epeakE s 350 < (1 + (8 / 3) * (2 / 3) ^ 350) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m350

theorem dc_neg_of_ge_m350 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 350)) / 16 + G / (64 * 3 ^ 350))
        + epeakE s 350)
    (hs : 955 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m350

theorem threshold_m351 : epeakE 958 351 < (1 + (8 / 3) * (2 / 3) ^ 351) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 958) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 958) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (958 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 350) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 351) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 352) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 351) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m351 {s : ℕ} (hs : 958 ≤ s) :
    epeakE s 351 < (1 + (8 / 3) * (2 / 3) ^ 351) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m351

theorem dc_neg_of_ge_m351 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 351)) / 16 + G / (64 * 3 ^ 351))
        + epeakE s 351)
    (hs : 958 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m351

end CollatzConjecture.EPeakDcThresholdsExt43
