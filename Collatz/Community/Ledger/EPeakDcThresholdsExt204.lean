import Collatz.Community.Ledger.EPeakDcThresholdsExt197

-- dc thresholds, importing landed Ext197. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt204

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1632 : epeakE 4429 1632 < (1 + (8 / 3) * (2 / 3) ^ 1632) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4429) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4429) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4429 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1631) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1632) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1633) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1632) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1632 {s : ℕ} (hs : 4429 ≤ s) :
    epeakE s 1632 < (1 + (8 / 3) * (2 / 3) ^ 1632) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1632
theorem dc_neg_of_ge_m1632 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1632)) / 16 + G / (64 * 3 ^ 1632)) + epeakE s 1632)
    (hs : 4429 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1632


theorem threshold_m1633 : epeakE 4432 1633 < (1 + (8 / 3) * (2 / 3) ^ 1633) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4432) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4432) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4432 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1632) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1633) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1634) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1633) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1633 {s : ℕ} (hs : 4432 ≤ s) :
    epeakE s 1633 < (1 + (8 / 3) * (2 / 3) ^ 1633) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1633
theorem dc_neg_of_ge_m1633 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1633)) / 16 + G / (64 * 3 ^ 1633)) + epeakE s 1633)
    (hs : 4432 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1633


theorem threshold_m1634 : epeakE 4434 1634 < (1 + (8 / 3) * (2 / 3) ^ 1634) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4434) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4434) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4434 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1633) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1634) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1635) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1634) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1634 {s : ℕ} (hs : 4434 ≤ s) :
    epeakE s 1634 < (1 + (8 / 3) * (2 / 3) ^ 1634) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1634
theorem dc_neg_of_ge_m1634 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1634)) / 16 + G / (64 * 3 ^ 1634)) + epeakE s 1634)
    (hs : 4434 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1634


theorem threshold_m1635 : epeakE 4437 1635 < (1 + (8 / 3) * (2 / 3) ^ 1635) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4437) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4437) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4437 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1634) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1635) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1636) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1635) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1635 {s : ℕ} (hs : 4437 ≤ s) :
    epeakE s 1635 < (1 + (8 / 3) * (2 / 3) ^ 1635) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1635
theorem dc_neg_of_ge_m1635 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1635)) / 16 + G / (64 * 3 ^ 1635)) + epeakE s 1635)
    (hs : 4437 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1635


theorem threshold_m1636 : epeakE 4440 1636 < (1 + (8 / 3) * (2 / 3) ^ 1636) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4440) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4440) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4440 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1635) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1636) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1637) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1636) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1636 {s : ℕ} (hs : 4440 ≤ s) :
    epeakE s 1636 < (1 + (8 / 3) * (2 / 3) ^ 1636) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1636
theorem dc_neg_of_ge_m1636 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1636)) / 16 + G / (64 * 3 ^ 1636)) + epeakE s 1636)
    (hs : 4440 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1636


theorem threshold_m1637 : epeakE 4442 1637 < (1 + (8 / 3) * (2 / 3) ^ 1637) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4442) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4442) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4442 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1636) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1637) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1638) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1637) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1637 {s : ℕ} (hs : 4442 ≤ s) :
    epeakE s 1637 < (1 + (8 / 3) * (2 / 3) ^ 1637) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1637
theorem dc_neg_of_ge_m1637 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1637)) / 16 + G / (64 * 3 ^ 1637)) + epeakE s 1637)
    (hs : 4442 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1637


theorem threshold_m1638 : epeakE 4445 1638 < (1 + (8 / 3) * (2 / 3) ^ 1638) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4445) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4445) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4445 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1637) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1638) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1639) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1638) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1638 {s : ℕ} (hs : 4445 ≤ s) :
    epeakE s 1638 < (1 + (8 / 3) * (2 / 3) ^ 1638) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1638
theorem dc_neg_of_ge_m1638 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1638)) / 16 + G / (64 * 3 ^ 1638)) + epeakE s 1638)
    (hs : 4445 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1638


theorem threshold_m1639 : epeakE 4448 1639 < (1 + (8 / 3) * (2 / 3) ^ 1639) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4448) = ((((108 / 125 : ℝ))) ^ 128) ^ 34 * (((108 / 125 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4448) = ((((2 / 3 : ℝ))) ^ 128) ^ 34 * (((2 / 3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4448 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1638) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1639) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1640) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1639) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1639 {s : ℕ} (hs : 4448 ≤ s) :
    epeakE s 1639 < (1 + (8 / 3) * (2 / 3) ^ 1639) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1639
theorem dc_neg_of_ge_m1639 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1639)) / 16 + G / (64 * 3 ^ 1639)) + epeakE s 1639)
    (hs : 4448 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1639


end CollatzConjecture.EPeakDcThresholdsExt204
