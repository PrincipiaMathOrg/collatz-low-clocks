import Collatz.Community.Ledger.EPeakDcThresholdsExt43

/- [lean-e] dc sign thresholds m=352..359 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext43; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt44

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m352 : epeakE 961 352 < (1 + (8 / 3) * (2 / 3) ^ 352) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 961) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 961) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (961 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 351) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 352) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 353) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 352) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m352 {s : ℕ} (hs : 961 ≤ s) :
    epeakE s 352 < (1 + (8 / 3) * (2 / 3) ^ 352) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m352

theorem dc_neg_of_ge_m352 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 352)) / 16 + G / (64 * 3 ^ 352))
        + epeakE s 352)
    (hs : 961 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m352

theorem threshold_m353 : epeakE 963 353 < (1 + (8 / 3) * (2 / 3) ^ 353) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 963) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 963) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (963 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 352) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 353) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 354) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 353) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m353 {s : ℕ} (hs : 963 ≤ s) :
    epeakE s 353 < (1 + (8 / 3) * (2 / 3) ^ 353) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m353

theorem dc_neg_of_ge_m353 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 353)) / 16 + G / (64 * 3 ^ 353))
        + epeakE s 353)
    (hs : 963 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m353

theorem threshold_m354 : epeakE 966 354 < (1 + (8 / 3) * (2 / 3) ^ 354) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 966) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 966) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (966 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 353) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 354) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 355) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 354) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m354 {s : ℕ} (hs : 966 ≤ s) :
    epeakE s 354 < (1 + (8 / 3) * (2 / 3) ^ 354) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m354

theorem dc_neg_of_ge_m354 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 354)) / 16 + G / (64 * 3 ^ 354))
        + epeakE s 354)
    (hs : 966 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m354

theorem threshold_m355 : epeakE 969 355 < (1 + (8 / 3) * (2 / 3) ^ 355) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 969) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 969) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (969 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 354) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 355) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 356) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 355) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m355 {s : ℕ} (hs : 969 ≤ s) :
    epeakE s 355 < (1 + (8 / 3) * (2 / 3) ^ 355) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m355

theorem dc_neg_of_ge_m355 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 355)) / 16 + G / (64 * 3 ^ 355))
        + epeakE s 355)
    (hs : 969 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m355

theorem threshold_m356 : epeakE 971 356 < (1 + (8 / 3) * (2 / 3) ^ 356) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 971) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 971) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (971 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 355) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 356) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 357) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 356) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m356 {s : ℕ} (hs : 971 ≤ s) :
    epeakE s 356 < (1 + (8 / 3) * (2 / 3) ^ 356) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m356

theorem dc_neg_of_ge_m356 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 356)) / 16 + G / (64 * 3 ^ 356))
        + epeakE s 356)
    (hs : 971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m356

theorem threshold_m357 : epeakE 974 357 < (1 + (8 / 3) * (2 / 3) ^ 357) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 974) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 974) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (974 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 356) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 357) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 358) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 357) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m357 {s : ℕ} (hs : 974 ≤ s) :
    epeakE s 357 < (1 + (8 / 3) * (2 / 3) ^ 357) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m357

theorem dc_neg_of_ge_m357 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 357)) / 16 + G / (64 * 3 ^ 357))
        + epeakE s 357)
    (hs : 974 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m357

theorem threshold_m358 : epeakE 977 358 < (1 + (8 / 3) * (2 / 3) ^ 358) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 977) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 977) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (977 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 357) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 358) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 359) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 358) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m358 {s : ℕ} (hs : 977 ≤ s) :
    epeakE s 358 < (1 + (8 / 3) * (2 / 3) ^ 358) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m358

theorem dc_neg_of_ge_m358 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 358)) / 16 + G / (64 * 3 ^ 358))
        + epeakE s 358)
    (hs : 977 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m358

theorem threshold_m359 : epeakE 980 359 < (1 + (8 / 3) * (2 / 3) ^ 359) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 980) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 980) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (980 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 358) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 359) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 360) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 359) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m359 {s : ℕ} (hs : 980 ≤ s) :
    epeakE s 359 < (1 + (8 / 3) * (2 / 3) ^ 359) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m359

theorem dc_neg_of_ge_m359 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 359)) / 16 + G / (64 * 3 ^ 359))
        + epeakE s 359)
    (hs : 980 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m359

end CollatzConjecture.EPeakDcThresholdsExt44
