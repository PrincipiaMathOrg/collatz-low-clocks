import Collatz.Community.Ledger.EPeakDcThresholdsExt61

/- [lean-e] dc sign thresholds m=496..503 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext61 as specified; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt62

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m496 : epeakE 1351 496 < (1 + (8 / 3) * (2 / 3) ^ 496) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1351) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1351) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1351 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 495) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 496) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 497) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 496) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m496 {s : ℕ} (hs : 1351 ≤ s) :
    epeakE s 496 < (1 + (8 / 3) * (2 / 3) ^ 496) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m496

theorem dc_neg_of_ge_m496 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 496)) / 16 + G / (64 * 3 ^ 496))
        + epeakE s 496)
    (hs : 1351 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m496

theorem threshold_m497 : epeakE 1354 497 < (1 + (8 / 3) * (2 / 3) ^ 497) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1354) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1354) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1354 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 496) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 497) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 498) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 497) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m497 {s : ℕ} (hs : 1354 ≤ s) :
    epeakE s 497 < (1 + (8 / 3) * (2 / 3) ^ 497) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m497

theorem dc_neg_of_ge_m497 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 497)) / 16 + G / (64 * 3 ^ 497))
        + epeakE s 497)
    (hs : 1354 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m497

theorem threshold_m498 : epeakE 1356 498 < (1 + (8 / 3) * (2 / 3) ^ 498) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1356) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1356) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1356 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 497) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 498) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 499) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 498) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m498 {s : ℕ} (hs : 1356 ≤ s) :
    epeakE s 498 < (1 + (8 / 3) * (2 / 3) ^ 498) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m498

theorem dc_neg_of_ge_m498 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 498)) / 16 + G / (64 * 3 ^ 498))
        + epeakE s 498)
    (hs : 1356 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m498

theorem threshold_m499 : epeakE 1359 499 < (1 + (8 / 3) * (2 / 3) ^ 499) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1359) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1359) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1359 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 498) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 499) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 500) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 499) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m499 {s : ℕ} (hs : 1359 ≤ s) :
    epeakE s 499 < (1 + (8 / 3) * (2 / 3) ^ 499) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m499

theorem dc_neg_of_ge_m499 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 499)) / 16 + G / (64 * 3 ^ 499))
        + epeakE s 499)
    (hs : 1359 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m499

theorem threshold_m500 : epeakE 1362 500 < (1 + (8 / 3) * (2 / 3) ^ 500) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1362) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1362) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1362 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 499) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 500) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 501) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 500) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m500 {s : ℕ} (hs : 1362 ≤ s) :
    epeakE s 500 < (1 + (8 / 3) * (2 / 3) ^ 500) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m500

theorem dc_neg_of_ge_m500 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 500)) / 16 + G / (64 * 3 ^ 500))
        + epeakE s 500)
    (hs : 1362 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m500

theorem threshold_m501 : epeakE 1364 501 < (1 + (8 / 3) * (2 / 3) ^ 501) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1364) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1364) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1364 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 500) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 501) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 502) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 501) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m501 {s : ℕ} (hs : 1364 ≤ s) :
    epeakE s 501 < (1 + (8 / 3) * (2 / 3) ^ 501) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m501

theorem dc_neg_of_ge_m501 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 501)) / 16 + G / (64 * 3 ^ 501))
        + epeakE s 501)
    (hs : 1364 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m501

theorem threshold_m502 : epeakE 1367 502 < (1 + (8 / 3) * (2 / 3) ^ 502) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1367) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1367) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1367 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 501) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 502) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 503) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 502) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m502 {s : ℕ} (hs : 1367 ≤ s) :
    epeakE s 502 < (1 + (8 / 3) * (2 / 3) ^ 502) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m502

theorem dc_neg_of_ge_m502 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 502)) / 16 + G / (64 * 3 ^ 502))
        + epeakE s 502)
    (hs : 1367 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m502

theorem threshold_m503 : epeakE 1370 503 < (1 + (8 / 3) * (2 / 3) ^ 503) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1370) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1370) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1370 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 502) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 503) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 504) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 503) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m503 {s : ℕ} (hs : 1370 ≤ s) :
    epeakE s 503 < (1 + (8 / 3) * (2 / 3) ^ 503) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m503

theorem dc_neg_of_ge_m503 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 503)) / 16 + G / (64 * 3 ^ 503))
        + epeakE s 503)
    (hs : 1370 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m503

end CollatzConjecture.EPeakDcThresholdsExt62
