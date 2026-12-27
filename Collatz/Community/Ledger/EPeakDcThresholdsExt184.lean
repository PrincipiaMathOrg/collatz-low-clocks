import Collatz.Community.Ledger.EPeakDcThresholdsExt179

/- [lean-e] dc sign thresholds m=1472..1479 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext180-183 held unlanded at claim time, imports landed Ext179 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt184

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1472 : epeakE 3995 1472 < (1 + (8 / 3) * (2 / 3) ^ 1472) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3995) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3995) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3995 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1471) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1472) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1473) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1472) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1472 {s : ℕ} (hs : 3995 ≤ s) :
    epeakE s 1472 < (1 + (8 / 3) * (2 / 3) ^ 1472) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1472

theorem dc_neg_of_ge_m1472 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1472)) / 16 + G / (64 * 3 ^ 1472))
        + epeakE s 1472)
    (hs : 3995 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1472

theorem threshold_m1473 : epeakE 3998 1473 < (1 + (8 / 3) * (2 / 3) ^ 1473) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3998) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3998) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3998 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1472) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1473) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1474) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1473) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1473 {s : ℕ} (hs : 3998 ≤ s) :
    epeakE s 1473 < (1 + (8 / 3) * (2 / 3) ^ 1473) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1473

theorem dc_neg_of_ge_m1473 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1473)) / 16 + G / (64 * 3 ^ 1473))
        + epeakE s 1473)
    (hs : 3998 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1473

theorem threshold_m1474 : epeakE 4001 1474 < (1 + (8 / 3) * (2 / 3) ^ 1474) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4001) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4001) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4001 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1473) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1474) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1475) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1474) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1474 {s : ℕ} (hs : 4001 ≤ s) :
    epeakE s 1474 < (1 + (8 / 3) * (2 / 3) ^ 1474) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1474

theorem dc_neg_of_ge_m1474 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1474)) / 16 + G / (64 * 3 ^ 1474))
        + epeakE s 1474)
    (hs : 4001 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1474

theorem threshold_m1475 : epeakE 4003 1475 < (1 + (8 / 3) * (2 / 3) ^ 1475) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4003) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4003) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4003 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1474) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1475) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1476) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1475) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1475 {s : ℕ} (hs : 4003 ≤ s) :
    epeakE s 1475 < (1 + (8 / 3) * (2 / 3) ^ 1475) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1475

theorem dc_neg_of_ge_m1475 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1475)) / 16 + G / (64 * 3 ^ 1475))
        + epeakE s 1475)
    (hs : 4003 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1475

theorem threshold_m1476 : epeakE 4006 1476 < (1 + (8 / 3) * (2 / 3) ^ 1476) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4006) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4006) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4006 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1475) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1476) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1477) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1476) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1476 {s : ℕ} (hs : 4006 ≤ s) :
    epeakE s 1476 < (1 + (8 / 3) * (2 / 3) ^ 1476) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1476

theorem dc_neg_of_ge_m1476 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1476)) / 16 + G / (64 * 3 ^ 1476))
        + epeakE s 1476)
    (hs : 4006 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1476

theorem threshold_m1477 : epeakE 4009 1477 < (1 + (8 / 3) * (2 / 3) ^ 1477) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4009) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4009) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4009 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1476) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1477) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1478) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1477) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1477 {s : ℕ} (hs : 4009 ≤ s) :
    epeakE s 1477 < (1 + (8 / 3) * (2 / 3) ^ 1477) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1477

theorem dc_neg_of_ge_m1477 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1477)) / 16 + G / (64 * 3 ^ 1477))
        + epeakE s 1477)
    (hs : 4009 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1477

theorem threshold_m1478 : epeakE 4012 1478 < (1 + (8 / 3) * (2 / 3) ^ 1478) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4012) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4012) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4012 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1477) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1478) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1479) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1478) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1478 {s : ℕ} (hs : 4012 ≤ s) :
    epeakE s 1478 < (1 + (8 / 3) * (2 / 3) ^ 1478) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1478

theorem dc_neg_of_ge_m1478 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1478)) / 16 + G / (64 * 3 ^ 1478))
        + epeakE s 1478)
    (hs : 4012 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1478

theorem threshold_m1479 : epeakE 4014 1479 < (1 + (8 / 3) * (2 / 3) ^ 1479) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4014) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4014) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4014 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1478) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1479) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1480) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1479) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1479 {s : ℕ} (hs : 4014 ≤ s) :
    epeakE s 1479 < (1 + (8 / 3) * (2 / 3) ^ 1479) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1479

theorem dc_neg_of_ge_m1479 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1479)) / 16 + G / (64 * 3 ^ 1479))
        + epeakE s 1479)
    (hs : 4014 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1479

end CollatzConjecture.EPeakDcThresholdsExt184
