import Collatz.Community.Ledger.EPeakDcThresholdsExt73

/- [lean-e] dc sign thresholds m=600..607 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext74 held/unlanded at claim time, so imports landed Ext73 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt75

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m600 : epeakE 1633 600 < (1 + (8 / 3) * (2 / 3) ^ 600) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1633) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1633) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1633 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 599) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 600) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 601) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 600) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m600 {s : ℕ} (hs : 1633 ≤ s) :
    epeakE s 600 < (1 + (8 / 3) * (2 / 3) ^ 600) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m600

theorem dc_neg_of_ge_m600 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 600)) / 16 + G / (64 * 3 ^ 600))
        + epeakE s 600)
    (hs : 1633 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m600

theorem threshold_m601 : epeakE 1635 601 < (1 + (8 / 3) * (2 / 3) ^ 601) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1635) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1635) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1635 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 600) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 601) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 602) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 601) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m601 {s : ℕ} (hs : 1635 ≤ s) :
    epeakE s 601 < (1 + (8 / 3) * (2 / 3) ^ 601) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m601

theorem dc_neg_of_ge_m601 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 601)) / 16 + G / (64 * 3 ^ 601))
        + epeakE s 601)
    (hs : 1635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m601

theorem threshold_m602 : epeakE 1638 602 < (1 + (8 / 3) * (2 / 3) ^ 602) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1638) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1638) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1638 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 601) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 602) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 603) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 602) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m602 {s : ℕ} (hs : 1638 ≤ s) :
    epeakE s 602 < (1 + (8 / 3) * (2 / 3) ^ 602) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m602

theorem dc_neg_of_ge_m602 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 602)) / 16 + G / (64 * 3 ^ 602))
        + epeakE s 602)
    (hs : 1638 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m602

theorem threshold_m603 : epeakE 1641 603 < (1 + (8 / 3) * (2 / 3) ^ 603) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1641) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1641) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1641 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 602) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 603) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 604) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 603) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m603 {s : ℕ} (hs : 1641 ≤ s) :
    epeakE s 603 < (1 + (8 / 3) * (2 / 3) ^ 603) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m603

theorem dc_neg_of_ge_m603 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 603)) / 16 + G / (64 * 3 ^ 603))
        + epeakE s 603)
    (hs : 1641 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m603

theorem threshold_m604 : epeakE 1643 604 < (1 + (8 / 3) * (2 / 3) ^ 604) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1643) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1643) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1643 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 603) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 604) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 605) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 604) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m604 {s : ℕ} (hs : 1643 ≤ s) :
    epeakE s 604 < (1 + (8 / 3) * (2 / 3) ^ 604) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m604

theorem dc_neg_of_ge_m604 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 604)) / 16 + G / (64 * 3 ^ 604))
        + epeakE s 604)
    (hs : 1643 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m604

theorem threshold_m605 : epeakE 1646 605 < (1 + (8 / 3) * (2 / 3) ^ 605) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1646) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1646) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1646 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 604) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 605) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 606) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 605) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m605 {s : ℕ} (hs : 1646 ≤ s) :
    epeakE s 605 < (1 + (8 / 3) * (2 / 3) ^ 605) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m605

theorem dc_neg_of_ge_m605 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 605)) / 16 + G / (64 * 3 ^ 605))
        + epeakE s 605)
    (hs : 1646 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m605

theorem threshold_m606 : epeakE 1649 606 < (1 + (8 / 3) * (2 / 3) ^ 606) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1649) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1649) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1649 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 605) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 606) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 607) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 606) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m606 {s : ℕ} (hs : 1649 ≤ s) :
    epeakE s 606 < (1 + (8 / 3) * (2 / 3) ^ 606) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m606

theorem dc_neg_of_ge_m606 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 606)) / 16 + G / (64 * 3 ^ 606))
        + epeakE s 606)
    (hs : 1649 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m606

theorem threshold_m607 : epeakE 1652 607 < (1 + (8 / 3) * (2 / 3) ^ 607) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1652) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1652) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1652 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 606) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 607) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 608) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 607) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m607 {s : ℕ} (hs : 1652 ≤ s) :
    epeakE s 607 < (1 + (8 / 3) * (2 / 3) ^ 607) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m607

theorem dc_neg_of_ge_m607 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 607)) / 16 + G / (64 * 3 ^ 607))
        + epeakE s 607)
    (hs : 1652 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m607

end CollatzConjecture.EPeakDcThresholdsExt75
