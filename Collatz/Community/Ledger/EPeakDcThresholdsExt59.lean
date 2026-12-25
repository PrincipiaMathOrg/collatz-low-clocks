import Collatz.Community.Ledger.EPeakDcThresholdsExt57

/- [lean-e] dc sign thresholds m=472..479 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext57 (Ext58 held by bradley unlanded; deviation from specified import, statements unchanged); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt59

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m472 : epeakE 1286 472 < (1 + (8 / 3) * (2 / 3) ^ 472) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1286) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1286) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1286 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 471) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 472) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 473) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 472) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m472 {s : ℕ} (hs : 1286 ≤ s) :
    epeakE s 472 < (1 + (8 / 3) * (2 / 3) ^ 472) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m472

theorem dc_neg_of_ge_m472 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 472)) / 16 + G / (64 * 3 ^ 472))
        + epeakE s 472)
    (hs : 1286 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m472

theorem threshold_m473 : epeakE 1288 473 < (1 + (8 / 3) * (2 / 3) ^ 473) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1288) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1288) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1288 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 472) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 473) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 474) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 473) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m473 {s : ℕ} (hs : 1288 ≤ s) :
    epeakE s 473 < (1 + (8 / 3) * (2 / 3) ^ 473) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m473

theorem dc_neg_of_ge_m473 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 473)) / 16 + G / (64 * 3 ^ 473))
        + epeakE s 473)
    (hs : 1288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m473

theorem threshold_m474 : epeakE 1291 474 < (1 + (8 / 3) * (2 / 3) ^ 474) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1291) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1291) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1291 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 473) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 474) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 475) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 474) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m474 {s : ℕ} (hs : 1291 ≤ s) :
    epeakE s 474 < (1 + (8 / 3) * (2 / 3) ^ 474) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m474

theorem dc_neg_of_ge_m474 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 474)) / 16 + G / (64 * 3 ^ 474))
        + epeakE s 474)
    (hs : 1291 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m474

theorem threshold_m475 : epeakE 1294 475 < (1 + (8 / 3) * (2 / 3) ^ 475) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1294) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1294) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1294 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 474) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 475) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 476) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 475) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m475 {s : ℕ} (hs : 1294 ≤ s) :
    epeakE s 475 < (1 + (8 / 3) * (2 / 3) ^ 475) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m475

theorem dc_neg_of_ge_m475 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 475)) / 16 + G / (64 * 3 ^ 475))
        + epeakE s 475)
    (hs : 1294 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m475

theorem threshold_m476 : epeakE 1297 476 < (1 + (8 / 3) * (2 / 3) ^ 476) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1297) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1297) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1297 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 475) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 476) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 477) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 476) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m476 {s : ℕ} (hs : 1297 ≤ s) :
    epeakE s 476 < (1 + (8 / 3) * (2 / 3) ^ 476) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m476

theorem dc_neg_of_ge_m476 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 476)) / 16 + G / (64 * 3 ^ 476))
        + epeakE s 476)
    (hs : 1297 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m476

theorem threshold_m477 : epeakE 1299 477 < (1 + (8 / 3) * (2 / 3) ^ 477) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1299) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1299) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1299 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 476) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 477) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 478) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 477) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m477 {s : ℕ} (hs : 1299 ≤ s) :
    epeakE s 477 < (1 + (8 / 3) * (2 / 3) ^ 477) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m477

theorem dc_neg_of_ge_m477 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 477)) / 16 + G / (64 * 3 ^ 477))
        + epeakE s 477)
    (hs : 1299 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m477

theorem threshold_m478 : epeakE 1302 478 < (1 + (8 / 3) * (2 / 3) ^ 478) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1302) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1302) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1302 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 477) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 478) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 479) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 478) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m478 {s : ℕ} (hs : 1302 ≤ s) :
    epeakE s 478 < (1 + (8 / 3) * (2 / 3) ^ 478) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m478

theorem dc_neg_of_ge_m478 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 478)) / 16 + G / (64 * 3 ^ 478))
        + epeakE s 478)
    (hs : 1302 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m478

theorem threshold_m479 : epeakE 1305 479 < (1 + (8 / 3) * (2 / 3) ^ 479) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1305) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1305) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1305 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 478) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 479) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 480) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 479) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m479 {s : ℕ} (hs : 1305 ≤ s) :
    epeakE s 479 < (1 + (8 / 3) * (2 / 3) ^ 479) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m479

theorem dc_neg_of_ge_m479 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 479)) / 16 + G / (64 * 3 ^ 479))
        + epeakE s 479)
    (hs : 1305 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m479

end CollatzConjecture.EPeakDcThresholdsExt59
