import Collatz.Community.Ledger.EPeakDcThresholdsExt195

/- [lean-e] dc sign thresholds m=1608..1615 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext196-200 held unlanded at claim time, imports landed Ext195 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt201

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1608 : epeakE 4364 1608 < (1 + (8 / 3) * (2 / 3) ^ 1608) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4364) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4364) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4364 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1607) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1608) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1609) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1608) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1608 {s : ℕ} (hs : 4364 ≤ s) :
    epeakE s 1608 < (1 + (8 / 3) * (2 / 3) ^ 1608) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1608

theorem dc_neg_of_ge_m1608 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1608)) / 16 + G / (64 * 3 ^ 1608))
        + epeakE s 1608)
    (hs : 4364 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1608

theorem threshold_m1609 : epeakE 4366 1609 < (1 + (8 / 3) * (2 / 3) ^ 1609) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4366) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4366) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4366 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1608) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1609) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1610) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1609) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1609 {s : ℕ} (hs : 4366 ≤ s) :
    epeakE s 1609 < (1 + (8 / 3) * (2 / 3) ^ 1609) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1609

theorem dc_neg_of_ge_m1609 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1609)) / 16 + G / (64 * 3 ^ 1609))
        + epeakE s 1609)
    (hs : 4366 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1609

theorem threshold_m1610 : epeakE 4369 1610 < (1 + (8 / 3) * (2 / 3) ^ 1610) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4369) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4369) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4369 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1609) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1610) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1611) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1610) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1610 {s : ℕ} (hs : 4369 ≤ s) :
    epeakE s 1610 < (1 + (8 / 3) * (2 / 3) ^ 1610) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1610

theorem dc_neg_of_ge_m1610 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1610)) / 16 + G / (64 * 3 ^ 1610))
        + epeakE s 1610)
    (hs : 4369 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1610

theorem threshold_m1611 : epeakE 4372 1611 < (1 + (8 / 3) * (2 / 3) ^ 1611) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4372) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4372) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4372 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1610) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1611) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1612) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1611) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1611 {s : ℕ} (hs : 4372 ≤ s) :
    epeakE s 1611 < (1 + (8 / 3) * (2 / 3) ^ 1611) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1611

theorem dc_neg_of_ge_m1611 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1611)) / 16 + G / (64 * 3 ^ 1611))
        + epeakE s 1611)
    (hs : 4372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1611

theorem threshold_m1612 : epeakE 4375 1612 < (1 + (8 / 3) * (2 / 3) ^ 1612) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4375) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4375) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4375 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1611) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1612) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1613) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1612) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1612 {s : ℕ} (hs : 4375 ≤ s) :
    epeakE s 1612 < (1 + (8 / 3) * (2 / 3) ^ 1612) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1612

theorem dc_neg_of_ge_m1612 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1612)) / 16 + G / (64 * 3 ^ 1612))
        + epeakE s 1612)
    (hs : 4375 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1612

theorem threshold_m1613 : epeakE 4377 1613 < (1 + (8 / 3) * (2 / 3) ^ 1613) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4377) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4377) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4377 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1612) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1613) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1614) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1613) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1613 {s : ℕ} (hs : 4377 ≤ s) :
    epeakE s 1613 < (1 + (8 / 3) * (2 / 3) ^ 1613) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1613

theorem dc_neg_of_ge_m1613 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1613)) / 16 + G / (64 * 3 ^ 1613))
        + epeakE s 1613)
    (hs : 4377 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1613

theorem threshold_m1614 : epeakE 4380 1614 < (1 + (8 / 3) * (2 / 3) ^ 1614) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4380) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4380) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4380 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1613) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1614) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1615) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1614) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1614 {s : ℕ} (hs : 4380 ≤ s) :
    epeakE s 1614 < (1 + (8 / 3) * (2 / 3) ^ 1614) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1614

theorem dc_neg_of_ge_m1614 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1614)) / 16 + G / (64 * 3 ^ 1614))
        + epeakE s 1614)
    (hs : 4380 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1614

theorem threshold_m1615 : epeakE 4383 1615 < (1 + (8 / 3) * (2 / 3) ^ 1615) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4383) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4383) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4383 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1614) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1615) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1616) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1615) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1615 {s : ℕ} (hs : 4383 ≤ s) :
    epeakE s 1615 < (1 + (8 / 3) * (2 / 3) ^ 1615) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1615

theorem dc_neg_of_ge_m1615 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1615)) / 16 + G / (64 * 3 ^ 1615))
        + epeakE s 1615)
    (hs : 4383 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1615

end CollatzConjecture.EPeakDcThresholdsExt201
