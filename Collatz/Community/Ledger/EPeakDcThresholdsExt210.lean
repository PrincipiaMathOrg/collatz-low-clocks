import Collatz.Community.Ledger.EPeakDcThresholdsExt196

-- [lean-e] dc sign thresholds m=1680..1687 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt196; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt210

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1680 : epeakE 4559 1680 < (1 + (8 / 3) * (2 / 3) ^ 1680) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4559) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4559) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4559 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1679) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1680) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1681) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1680) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1680 {s : ℕ} (hs : 4559 ≤ s) :
    epeakE s 1680 < (1 + (8 / 3) * (2 / 3) ^ 1680) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1680

theorem dc_neg_of_ge_m1680 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1680)) / 16 + G / (64 * 3 ^ 1680))
        + epeakE s 1680)
    (hs : 4559 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1680


theorem threshold_m1681 : epeakE 4562 1681 < (1 + (8 / 3) * (2 / 3) ^ 1681) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4562) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4562) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4562 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1680) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1681) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1682) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1681) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1681 {s : ℕ} (hs : 4562 ≤ s) :
    epeakE s 1681 < (1 + (8 / 3) * (2 / 3) ^ 1681) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1681

theorem dc_neg_of_ge_m1681 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1681)) / 16 + G / (64 * 3 ^ 1681))
        + epeakE s 1681)
    (hs : 4562 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1681


theorem threshold_m1682 : epeakE 4564 1682 < (1 + (8 / 3) * (2 / 3) ^ 1682) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4564) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4564) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4564 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1681) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1682) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1683) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1682) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1682 {s : ℕ} (hs : 4564 ≤ s) :
    epeakE s 1682 < (1 + (8 / 3) * (2 / 3) ^ 1682) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1682

theorem dc_neg_of_ge_m1682 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1682)) / 16 + G / (64 * 3 ^ 1682))
        + epeakE s 1682)
    (hs : 4564 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1682


theorem threshold_m1683 : epeakE 4567 1683 < (1 + (8 / 3) * (2 / 3) ^ 1683) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4567) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4567) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4567 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1682) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1683) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1684) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1683) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1683 {s : ℕ} (hs : 4567 ≤ s) :
    epeakE s 1683 < (1 + (8 / 3) * (2 / 3) ^ 1683) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1683

theorem dc_neg_of_ge_m1683 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1683)) / 16 + G / (64 * 3 ^ 1683))
        + epeakE s 1683)
    (hs : 4567 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1683


theorem threshold_m1684 : epeakE 4570 1684 < (1 + (8 / 3) * (2 / 3) ^ 1684) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4570) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4570) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4570 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1683) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1684) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1685) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1684) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1684 {s : ℕ} (hs : 4570 ≤ s) :
    epeakE s 1684 < (1 + (8 / 3) * (2 / 3) ^ 1684) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1684

theorem dc_neg_of_ge_m1684 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1684)) / 16 + G / (64 * 3 ^ 1684))
        + epeakE s 1684)
    (hs : 4570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1684


theorem threshold_m1685 : epeakE 4572 1685 < (1 + (8 / 3) * (2 / 3) ^ 1685) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4572) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4572) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4572 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1684) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1685) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1686) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1685) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1685 {s : ℕ} (hs : 4572 ≤ s) :
    epeakE s 1685 < (1 + (8 / 3) * (2 / 3) ^ 1685) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1685

theorem dc_neg_of_ge_m1685 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1685)) / 16 + G / (64 * 3 ^ 1685))
        + epeakE s 1685)
    (hs : 4572 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1685


theorem threshold_m1686 : epeakE 4575 1686 < (1 + (8 / 3) * (2 / 3) ^ 1686) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4575) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4575) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4575 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1685) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1686) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1687) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1686) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1686 {s : ℕ} (hs : 4575 ≤ s) :
    epeakE s 1686 < (1 + (8 / 3) * (2 / 3) ^ 1686) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1686

theorem dc_neg_of_ge_m1686 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1686)) / 16 + G / (64 * 3 ^ 1686))
        + epeakE s 1686)
    (hs : 4575 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1686


theorem threshold_m1687 : epeakE 4578 1687 < (1 + (8 / 3) * (2 / 3) ^ 1687) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4578) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4578) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4578 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1686) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1687) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1688) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1687) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1687 {s : ℕ} (hs : 4578 ≤ s) :
    epeakE s 1687 < (1 + (8 / 3) * (2 / 3) ^ 1687) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1687

theorem dc_neg_of_ge_m1687 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1687)) / 16 + G / (64 * 3 ^ 1687))
        + epeakE s 1687)
    (hs : 4578 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1687


end CollatzConjecture.EPeakDcThresholdsExt210
