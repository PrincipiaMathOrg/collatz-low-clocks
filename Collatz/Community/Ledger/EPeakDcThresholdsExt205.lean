import Collatz.Community.Ledger.EPeakDcThresholdsExt201

/- [lean-e] dc sign thresholds m=1640..1647 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext202-204 held unlanded at claim time, imports landed Ext201 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt205

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1640 : epeakE 4450 1640 < (1 + (8 / 3) * (2 / 3) ^ 1640) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4450) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4450) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4450 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1639) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1640) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1641) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1640) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1640 {s : ℕ} (hs : 4450 ≤ s) :
    epeakE s 1640 < (1 + (8 / 3) * (2 / 3) ^ 1640) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1640

theorem dc_neg_of_ge_m1640 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1640)) / 16 + G / (64 * 3 ^ 1640))
        + epeakE s 1640)
    (hs : 4450 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1640

theorem threshold_m1641 : epeakE 4453 1641 < (1 + (8 / 3) * (2 / 3) ^ 1641) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4453) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4453) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4453 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1640) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1641) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1642) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1641) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1641 {s : ℕ} (hs : 4453 ≤ s) :
    epeakE s 1641 < (1 + (8 / 3) * (2 / 3) ^ 1641) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1641

theorem dc_neg_of_ge_m1641 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1641)) / 16 + G / (64 * 3 ^ 1641))
        + epeakE s 1641)
    (hs : 4453 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1641

theorem threshold_m1642 : epeakE 4456 1642 < (1 + (8 / 3) * (2 / 3) ^ 1642) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4456) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4456) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4456 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1641) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1642) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1643) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1642) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1642 {s : ℕ} (hs : 4456 ≤ s) :
    epeakE s 1642 < (1 + (8 / 3) * (2 / 3) ^ 1642) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1642

theorem dc_neg_of_ge_m1642 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1642)) / 16 + G / (64 * 3 ^ 1642))
        + epeakE s 1642)
    (hs : 4456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1642

theorem threshold_m1643 : epeakE 4459 1643 < (1 + (8 / 3) * (2 / 3) ^ 1643) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4459) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4459) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4459 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1642) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1643) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1644) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1643) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1643 {s : ℕ} (hs : 4459 ≤ s) :
    epeakE s 1643 < (1 + (8 / 3) * (2 / 3) ^ 1643) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1643

theorem dc_neg_of_ge_m1643 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1643)) / 16 + G / (64 * 3 ^ 1643))
        + epeakE s 1643)
    (hs : 4459 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1643

theorem threshold_m1644 : epeakE 4461 1644 < (1 + (8 / 3) * (2 / 3) ^ 1644) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4461) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4461) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4461 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1643) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1644) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1645) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1644) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1644 {s : ℕ} (hs : 4461 ≤ s) :
    epeakE s 1644 < (1 + (8 / 3) * (2 / 3) ^ 1644) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1644

theorem dc_neg_of_ge_m1644 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1644)) / 16 + G / (64 * 3 ^ 1644))
        + epeakE s 1644)
    (hs : 4461 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1644

theorem threshold_m1645 : epeakE 4464 1645 < (1 + (8 / 3) * (2 / 3) ^ 1645) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4464) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4464) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4464 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1644) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1645) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1646) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1645) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1645 {s : ℕ} (hs : 4464 ≤ s) :
    epeakE s 1645 < (1 + (8 / 3) * (2 / 3) ^ 1645) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1645

theorem dc_neg_of_ge_m1645 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1645)) / 16 + G / (64 * 3 ^ 1645))
        + epeakE s 1645)
    (hs : 4464 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1645

theorem threshold_m1646 : epeakE 4467 1646 < (1 + (8 / 3) * (2 / 3) ^ 1646) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4467) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4467) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4467 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1645) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1646) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1647) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1646) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1646 {s : ℕ} (hs : 4467 ≤ s) :
    epeakE s 1646 < (1 + (8 / 3) * (2 / 3) ^ 1646) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1646

theorem dc_neg_of_ge_m1646 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1646)) / 16 + G / (64 * 3 ^ 1646))
        + epeakE s 1646)
    (hs : 4467 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1646

theorem threshold_m1647 : epeakE 4469 1647 < (1 + (8 / 3) * (2 / 3) ^ 1647) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4469) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4469) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4469 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1646) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1647) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1648) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1647) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1647 {s : ℕ} (hs : 4469 ≤ s) :
    epeakE s 1647 < (1 + (8 / 3) * (2 / 3) ^ 1647) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1647

theorem dc_neg_of_ge_m1647 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1647)) / 16 + G / (64 * 3 ^ 1647))
        + epeakE s 1647)
    (hs : 4469 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1647

end CollatzConjecture.EPeakDcThresholdsExt205
