import Collatz.Community.Ledger.EPeakDcThresholdsExt191

-- [lean-e] dc sign thresholds m=1648..1655 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt191; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt206

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1648 : epeakE 4472 1648 < (1 + (8 / 3) * (2 / 3) ^ 1648) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4472) = (((108 / 125 : ℝ)) ^ 128) ^ 34 * ((108 / 125 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4472) = (((2 / 3 : ℝ)) ^ 128) ^ 34 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4474) = (((2 : ℝ)) ^ 128) ^ 34 * ((2 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1647) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1648) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1649) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1648) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1648 {s : ℕ} (hs : 4472 ≤ s) :
    epeakE s 1648 < (1 + (8 / 3) * (2 / 3) ^ 1648) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1648

theorem dc_neg_of_ge_m1648 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1648)) / 16 + G / (64 * 3 ^ 1648))
        + epeakE s 1648)
    (hs : 4472 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1648

theorem threshold_m1649 : epeakE 4475 1649 < (1 + (8 / 3) * (2 / 3) ^ 1649) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4475) = (((108 / 125 : ℝ)) ^ 128) ^ 34 * ((108 / 125 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4475) = (((2 / 3 : ℝ)) ^ 128) ^ 34 * ((2 / 3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4477) = (((2 : ℝ)) ^ 128) ^ 34 * ((2 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1648) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1649) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1650) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1649) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1649 {s : ℕ} (hs : 4475 ≤ s) :
    epeakE s 1649 < (1 + (8 / 3) * (2 / 3) ^ 1649) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1649

theorem dc_neg_of_ge_m1649 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1649)) / 16 + G / (64 * 3 ^ 1649))
        + epeakE s 1649)
    (hs : 4475 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1649

theorem threshold_m1650 : epeakE 4478 1650 < (1 + (8 / 3) * (2 / 3) ^ 1650) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4478) = (((108 / 125 : ℝ)) ^ 128) ^ 34 * ((108 / 125 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4478) = (((2 / 3 : ℝ)) ^ 128) ^ 34 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4480) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1649) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1650) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1651) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1650) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1650 {s : ℕ} (hs : 4478 ≤ s) :
    epeakE s 1650 < (1 + (8 / 3) * (2 / 3) ^ 1650) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1650

theorem dc_neg_of_ge_m1650 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1650)) / 16 + G / (64 * 3 ^ 1650))
        + epeakE s 1650)
    (hs : 4478 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1650

theorem threshold_m1651 : epeakE 4480 1651 < (1 + (8 / 3) * (2 / 3) ^ 1651) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4480) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4480) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4482) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1650) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1651) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1652) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1651) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1651 {s : ℕ} (hs : 4480 ≤ s) :
    epeakE s 1651 < (1 + (8 / 3) * (2 / 3) ^ 1651) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1651

theorem dc_neg_of_ge_m1651 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1651)) / 16 + G / (64 * 3 ^ 1651))
        + epeakE s 1651)
    (hs : 4480 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1651

theorem threshold_m1652 : epeakE 4483 1652 < (1 + (8 / 3) * (2 / 3) ^ 1652) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4483) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4483) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4485) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1651) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1652) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1653) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1652) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1652 {s : ℕ} (hs : 4483 ≤ s) :
    epeakE s 1652 < (1 + (8 / 3) * (2 / 3) ^ 1652) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1652

theorem dc_neg_of_ge_m1652 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1652)) / 16 + G / (64 * 3 ^ 1652))
        + epeakE s 1652)
    (hs : 4483 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1652

theorem threshold_m1653 : epeakE 4486 1653 < (1 + (8 / 3) * (2 / 3) ^ 1653) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4486) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4486) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4488) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1652) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1653) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1654) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1653) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1653 {s : ℕ} (hs : 4486 ≤ s) :
    epeakE s 1653 < (1 + (8 / 3) * (2 / 3) ^ 1653) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1653

theorem dc_neg_of_ge_m1653 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1653)) / 16 + G / (64 * 3 ^ 1653))
        + epeakE s 1653)
    (hs : 4486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1653

theorem threshold_m1654 : epeakE 4488 1654 < (1 + (8 / 3) * (2 / 3) ^ 1654) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4488) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4488) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4490) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1653) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1654) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1655) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1654) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1654 {s : ℕ} (hs : 4488 ≤ s) :
    epeakE s 1654 < (1 + (8 / 3) * (2 / 3) ^ 1654) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1654

theorem dc_neg_of_ge_m1654 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1654)) / 16 + G / (64 * 3 ^ 1654))
        + epeakE s 1654)
    (hs : 4488 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1654

theorem threshold_m1655 : epeakE 4491 1655 < (1 + (8 / 3) * (2 / 3) ^ 1655) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4491) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4491) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4493) = (((2 : ℝ)) ^ 128) ^ 35 * ((2 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1654) = (((2 : ℝ)) ^ 128) ^ 12 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1655) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1656) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1655) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1655 {s : ℕ} (hs : 4491 ≤ s) :
    epeakE s 1655 < (1 + (8 / 3) * (2 / 3) ^ 1655) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1655

theorem dc_neg_of_ge_m1655 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1655)) / 16 + G / (64 * 3 ^ 1655))
        + epeakE s 1655)
    (hs : 4491 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1655

end CollatzConjecture.EPeakDcThresholdsExt206
