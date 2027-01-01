import Collatz.Community.Ledger.EPeakDcThresholdsExt50

/- [lean-e] dc sign thresholds m=408..415 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt51

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m408 : epeakE 1112 408 < (1 + (8 / 3) * (2 / 3) ^ 408) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1112) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1112) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 408) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 408) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1112 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (408 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (408 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m408 {s : ℕ} (hs : 1112 ≤ s) :
    epeakE s 408 < (1 + (8 / 3) * (2 / 3) ^ 408) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m408

theorem dc_neg_of_ge_m408 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 408)) / 16 + G / (64 * 3 ^ 408))
        + epeakE s 408)
    (hs : 1112 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m408

theorem threshold_m409 : epeakE 1115 409 < (1 + (8 / 3) * (2 / 3) ^ 409) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1115) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1115) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 409) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 409) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1115 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (409 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (409 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m409 {s : ℕ} (hs : 1115 ≤ s) :
    epeakE s 409 < (1 + (8 / 3) * (2 / 3) ^ 409) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m409

theorem dc_neg_of_ge_m409 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 409)) / 16 + G / (64 * 3 ^ 409))
        + epeakE s 409)
    (hs : 1115 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m409

theorem threshold_m410 : epeakE 1118 410 < (1 + (8 / 3) * (2 / 3) ^ 410) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1118) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1118) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 410) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 410) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1118 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (410 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (410 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m410 {s : ℕ} (hs : 1118 ≤ s) :
    epeakE s 410 < (1 + (8 / 3) * (2 / 3) ^ 410) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m410

theorem dc_neg_of_ge_m410 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 410)) / 16 + G / (64 * 3 ^ 410))
        + epeakE s 410)
    (hs : 1118 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m410

theorem threshold_m411 : epeakE 1120 411 < (1 + (8 / 3) * (2 / 3) ^ 411) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1120) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1120) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 411) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 411) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1120 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (411 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (411 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m411 {s : ℕ} (hs : 1120 ≤ s) :
    epeakE s 411 < (1 + (8 / 3) * (2 / 3) ^ 411) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m411

theorem dc_neg_of_ge_m411 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 411)) / 16 + G / (64 * 3 ^ 411))
        + epeakE s 411)
    (hs : 1120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m411

theorem threshold_m412 : epeakE 1123 412 < (1 + (8 / 3) * (2 / 3) ^ 412) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1123) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1123) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 412) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 412) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1123 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (412 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (412 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m412 {s : ℕ} (hs : 1123 ≤ s) :
    epeakE s 412 < (1 + (8 / 3) * (2 / 3) ^ 412) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m412

theorem dc_neg_of_ge_m412 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 412)) / 16 + G / (64 * 3 ^ 412))
        + epeakE s 412)
    (hs : 1123 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m412

theorem threshold_m413 : epeakE 1126 413 < (1 + (8 / 3) * (2 / 3) ^ 413) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1126) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1126) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 413) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 413) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1126 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (413 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (413 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m413 {s : ℕ} (hs : 1126 ≤ s) :
    epeakE s 413 < (1 + (8 / 3) * (2 / 3) ^ 413) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m413

theorem dc_neg_of_ge_m413 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 413)) / 16 + G / (64 * 3 ^ 413))
        + epeakE s 413)
    (hs : 1126 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m413

theorem threshold_m414 : epeakE 1129 414 < (1 + (8 / 3) * (2 / 3) ^ 414) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1129) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1129) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 414) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 414) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1129 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (414 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (414 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m414 {s : ℕ} (hs : 1129 ≤ s) :
    epeakE s 414 < (1 + (8 / 3) * (2 / 3) ^ 414) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m414

theorem dc_neg_of_ge_m414 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 414)) / 16 + G / (64 * 3 ^ 414))
        + epeakE s 414)
    (hs : 1129 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m414

theorem threshold_m415 : epeakE 1131 415 < (1 + (8 / 3) * (2 / 3) ^ 415) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1131) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1131) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 415) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 415) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1131 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (415 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (415 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m415 {s : ℕ} (hs : 1131 ≤ s) :
    epeakE s 415 < (1 + (8 / 3) * (2 / 3) ^ 415) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m415

theorem dc_neg_of_ge_m415 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 415)) / 16 + G / (64 * 3 ^ 415))
        + epeakE s 415)
    (hs : 1131 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m415

end CollatzConjecture.EPeakDcThresholdsExt51
