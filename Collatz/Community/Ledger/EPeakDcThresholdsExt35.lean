import Collatz.Community.Ledger.EPeakDcThresholdsExt34

/- [lean-e] dc sign thresholds m=280..287 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext34; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt35

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m280 : epeakE 766 280 < (1 + (8 / 3) * (2 / 3) ^ 280) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 766) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 766) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (766 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 279) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 280) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 281) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 280) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m280 {s : ℕ} (hs : 766 ≤ s) :
    epeakE s 280 < (1 + (8 / 3) * (2 / 3) ^ 280) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m280

theorem dc_neg_of_ge_m280 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 280)) / 16 + G / (64 * 3 ^ 280))
        + epeakE s 280)
    (hs : 766 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m280

theorem threshold_m281 : epeakE 768 281 < (1 + (8 / 3) * (2 / 3) ^ 281) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 768) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 768) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (768 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 280) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 281) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 282) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 281) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m281 {s : ℕ} (hs : 768 ≤ s) :
    epeakE s 281 < (1 + (8 / 3) * (2 / 3) ^ 281) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m281

theorem dc_neg_of_ge_m281 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 281)) / 16 + G / (64 * 3 ^ 281))
        + epeakE s 281)
    (hs : 768 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m281

theorem threshold_m282 : epeakE 771 282 < (1 + (8 / 3) * (2 / 3) ^ 282) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 771) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 771) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (771 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 281) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 282) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 283) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 282) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m282 {s : ℕ} (hs : 771 ≤ s) :
    epeakE s 282 < (1 + (8 / 3) * (2 / 3) ^ 282) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m282

theorem dc_neg_of_ge_m282 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 282)) / 16 + G / (64 * 3 ^ 282))
        + epeakE s 282)
    (hs : 771 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m282

theorem threshold_m283 : epeakE 774 283 < (1 + (8 / 3) * (2 / 3) ^ 283) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 774) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 774) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (774 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 282) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 283) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 284) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 283) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m283 {s : ℕ} (hs : 774 ≤ s) :
    epeakE s 283 < (1 + (8 / 3) * (2 / 3) ^ 283) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m283

theorem dc_neg_of_ge_m283 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 283)) / 16 + G / (64 * 3 ^ 283))
        + epeakE s 283)
    (hs : 774 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m283

theorem threshold_m284 : epeakE 776 284 < (1 + (8 / 3) * (2 / 3) ^ 284) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 776) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 776) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (776 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 283) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 284) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 285) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 284) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m284 {s : ℕ} (hs : 776 ≤ s) :
    epeakE s 284 < (1 + (8 / 3) * (2 / 3) ^ 284) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m284

theorem dc_neg_of_ge_m284 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 284)) / 16 + G / (64 * 3 ^ 284))
        + epeakE s 284)
    (hs : 776 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m284

theorem threshold_m285 : epeakE 779 285 < (1 + (8 / 3) * (2 / 3) ^ 285) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 779) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 779) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (779 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 284) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 285) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 286) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 285) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m285 {s : ℕ} (hs : 779 ≤ s) :
    epeakE s 285 < (1 + (8 / 3) * (2 / 3) ^ 285) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m285

theorem dc_neg_of_ge_m285 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 285)) / 16 + G / (64 * 3 ^ 285))
        + epeakE s 285)
    (hs : 779 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m285

theorem threshold_m286 : epeakE 782 286 < (1 + (8 / 3) * (2 / 3) ^ 286) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 782) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 782) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (782 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 285) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 286) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 287) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 286) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m286 {s : ℕ} (hs : 782 ≤ s) :
    epeakE s 286 < (1 + (8 / 3) * (2 / 3) ^ 286) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m286

theorem dc_neg_of_ge_m286 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 286)) / 16 + G / (64 * 3 ^ 286))
        + epeakE s 286)
    (hs : 782 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m286

theorem threshold_m287 : epeakE 785 287 < (1 + (8 / 3) * (2 / 3) ^ 287) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 785) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 785) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (785 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 286) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 287) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 288) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 287) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m287 {s : ℕ} (hs : 785 ≤ s) :
    epeakE s 287 < (1 + (8 / 3) * (2 / 3) ^ 287) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m287

theorem dc_neg_of_ge_m287 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 287)) / 16 + G / (64 * 3 ^ 287))
        + epeakE s 287)
    (hs : 785 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m287

end CollatzConjecture.EPeakDcThresholdsExt35
