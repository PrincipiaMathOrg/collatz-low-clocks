import Collatz.Community.Ledger.EPeakDcThresholdsExt50

/- [lean-e] dc sign thresholds m=416..423 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext50 (Ext51 held unlanded; precedent); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt52

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m416 : epeakE 1134 416 < (1 + (8 / 3) * (2 / 3) ^ 416) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1134) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1134) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1134 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 415) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 416) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 417) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 416) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m416 {s : ℕ} (hs : 1134 ≤ s) :
    epeakE s 416 < (1 + (8 / 3) * (2 / 3) ^ 416) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m416

theorem dc_neg_of_ge_m416 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 416)) / 16 + G / (64 * 3 ^ 416))
        + epeakE s 416)
    (hs : 1134 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m416

theorem threshold_m417 : epeakE 1137 417 < (1 + (8 / 3) * (2 / 3) ^ 417) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1137) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1137) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1137 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 416) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 417) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 418) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 417) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m417 {s : ℕ} (hs : 1137 ≤ s) :
    epeakE s 417 < (1 + (8 / 3) * (2 / 3) ^ 417) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m417

theorem dc_neg_of_ge_m417 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 417)) / 16 + G / (64 * 3 ^ 417))
        + epeakE s 417)
    (hs : 1137 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m417

theorem threshold_m418 : epeakE 1139 418 < (1 + (8 / 3) * (2 / 3) ^ 418) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1139) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1139) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1139 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 417) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 418) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 419) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 418) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m418 {s : ℕ} (hs : 1139 ≤ s) :
    epeakE s 418 < (1 + (8 / 3) * (2 / 3) ^ 418) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m418

theorem dc_neg_of_ge_m418 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 418)) / 16 + G / (64 * 3 ^ 418))
        + epeakE s 418)
    (hs : 1139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m418

theorem threshold_m419 : epeakE 1142 419 < (1 + (8 / 3) * (2 / 3) ^ 419) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1142) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1142) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1142 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 418) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 419) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 420) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 419) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m419 {s : ℕ} (hs : 1142 ≤ s) :
    epeakE s 419 < (1 + (8 / 3) * (2 / 3) ^ 419) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m419

theorem dc_neg_of_ge_m419 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 419)) / 16 + G / (64 * 3 ^ 419))
        + epeakE s 419)
    (hs : 1142 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m419

theorem threshold_m420 : epeakE 1145 420 < (1 + (8 / 3) * (2 / 3) ^ 420) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1145) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1145) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1145 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 419) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 420) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 421) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 420) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m420 {s : ℕ} (hs : 1145 ≤ s) :
    epeakE s 420 < (1 + (8 / 3) * (2 / 3) ^ 420) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m420

theorem dc_neg_of_ge_m420 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 420)) / 16 + G / (64 * 3 ^ 420))
        + epeakE s 420)
    (hs : 1145 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m420

theorem threshold_m421 : epeakE 1148 421 < (1 + (8 / 3) * (2 / 3) ^ 421) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1148) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1148) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1148 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 420) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 421) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 422) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 421) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m421 {s : ℕ} (hs : 1148 ≤ s) :
    epeakE s 421 < (1 + (8 / 3) * (2 / 3) ^ 421) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m421

theorem dc_neg_of_ge_m421 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 421)) / 16 + G / (64 * 3 ^ 421))
        + epeakE s 421)
    (hs : 1148 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m421

theorem threshold_m422 : epeakE 1150 422 < (1 + (8 / 3) * (2 / 3) ^ 422) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1150) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1150) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1150 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 421) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 422) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 423) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 422) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m422 {s : ℕ} (hs : 1150 ≤ s) :
    epeakE s 422 < (1 + (8 / 3) * (2 / 3) ^ 422) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m422

theorem dc_neg_of_ge_m422 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 422)) / 16 + G / (64 * 3 ^ 422))
        + epeakE s 422)
    (hs : 1150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m422

theorem threshold_m423 : epeakE 1153 423 < (1 + (8 / 3) * (2 / 3) ^ 423) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1153) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1153) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1153 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 422) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 423) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 424) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 423) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m423 {s : ℕ} (hs : 1153 ≤ s) :
    epeakE s 423 < (1 + (8 / 3) * (2 / 3) ^ 423) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m423

theorem dc_neg_of_ge_m423 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 423)) / 16 + G / (64 * 3 ^ 423))
        + epeakE s 423)
    (hs : 1153 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m423

end CollatzConjecture.EPeakDcThresholdsExt52
