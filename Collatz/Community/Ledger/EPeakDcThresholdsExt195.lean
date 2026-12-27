import Collatz.Community.Ledger.EPeakDcThresholdsExt188

/- [lean-e] dc sign thresholds m=1560..1567 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext189-194 held unlanded at claim time, imports landed Ext188 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt195

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1560 : epeakE 4234 1560 < (1 + (8 / 3) * (2 / 3) ^ 1560) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4234) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4234) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4234 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1559) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1560) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1561) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1560) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1560 {s : ℕ} (hs : 4234 ≤ s) :
    epeakE s 1560 < (1 + (8 / 3) * (2 / 3) ^ 1560) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1560

theorem dc_neg_of_ge_m1560 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1560)) / 16 + G / (64 * 3 ^ 1560))
        + epeakE s 1560)
    (hs : 4234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1560

theorem threshold_m1561 : epeakE 4236 1561 < (1 + (8 / 3) * (2 / 3) ^ 1561) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4236) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4236) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4236 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1560) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1561) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1562) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1561) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1561 {s : ℕ} (hs : 4236 ≤ s) :
    epeakE s 1561 < (1 + (8 / 3) * (2 / 3) ^ 1561) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1561

theorem dc_neg_of_ge_m1561 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1561)) / 16 + G / (64 * 3 ^ 1561))
        + epeakE s 1561)
    (hs : 4236 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1561

theorem threshold_m1562 : epeakE 4239 1562 < (1 + (8 / 3) * (2 / 3) ^ 1562) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4239) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4239) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4239 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1561) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1562) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1563) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1562) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1562 {s : ℕ} (hs : 4239 ≤ s) :
    epeakE s 1562 < (1 + (8 / 3) * (2 / 3) ^ 1562) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1562

theorem dc_neg_of_ge_m1562 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1562)) / 16 + G / (64 * 3 ^ 1562))
        + epeakE s 1562)
    (hs : 4239 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1562

theorem threshold_m1563 : epeakE 4242 1563 < (1 + (8 / 3) * (2 / 3) ^ 1563) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4242) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4242) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4242 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1562) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1563) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1564) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1563) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1563 {s : ℕ} (hs : 4242 ≤ s) :
    epeakE s 1563 < (1 + (8 / 3) * (2 / 3) ^ 1563) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1563

theorem dc_neg_of_ge_m1563 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1563)) / 16 + G / (64 * 3 ^ 1563))
        + epeakE s 1563)
    (hs : 4242 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1563

theorem threshold_m1564 : epeakE 4245 1564 < (1 + (8 / 3) * (2 / 3) ^ 1564) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4245) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4245) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4245 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1563) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1564) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1565) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1564) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1564 {s : ℕ} (hs : 4245 ≤ s) :
    epeakE s 1564 < (1 + (8 / 3) * (2 / 3) ^ 1564) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1564

theorem dc_neg_of_ge_m1564 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1564)) / 16 + G / (64 * 3 ^ 1564))
        + epeakE s 1564)
    (hs : 4245 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1564

theorem threshold_m1565 : epeakE 4247 1565 < (1 + (8 / 3) * (2 / 3) ^ 1565) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4247) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4247) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4247 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1564) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1565) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1566) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1565) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1565 {s : ℕ} (hs : 4247 ≤ s) :
    epeakE s 1565 < (1 + (8 / 3) * (2 / 3) ^ 1565) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1565

theorem dc_neg_of_ge_m1565 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1565)) / 16 + G / (64 * 3 ^ 1565))
        + epeakE s 1565)
    (hs : 4247 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1565

theorem threshold_m1566 : epeakE 4250 1566 < (1 + (8 / 3) * (2 / 3) ^ 1566) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4250) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4250) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4250 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1565) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1566) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1567) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1566) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1566 {s : ℕ} (hs : 4250 ≤ s) :
    epeakE s 1566 < (1 + (8 / 3) * (2 / 3) ^ 1566) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1566

theorem dc_neg_of_ge_m1566 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1566)) / 16 + G / (64 * 3 ^ 1566))
        + epeakE s 1566)
    (hs : 4250 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1566

theorem threshold_m1567 : epeakE 4253 1567 < (1 + (8 / 3) * (2 / 3) ^ 1567) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4253) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4253) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4253 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1566) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1567) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1568) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1567) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1567 {s : ℕ} (hs : 4253 ≤ s) :
    epeakE s 1567 < (1 + (8 / 3) * (2 / 3) ^ 1567) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1567

theorem dc_neg_of_ge_m1567 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1567)) / 16 + G / (64 * 3 ^ 1567))
        + epeakE s 1567)
    (hs : 4253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1567

end CollatzConjecture.EPeakDcThresholdsExt195
