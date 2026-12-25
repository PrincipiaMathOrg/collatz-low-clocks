import Collatz.Community.Ledger.EPeakDcThresholdsExt207

/- [lean-e] dc sign thresholds m=1712..1719 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt207; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt214

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1712 : epeakE 4646 1712 < (1 + (8 / 3) * (2 / 3) ^ 1712) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4646) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4646) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4646 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1711) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1712) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1713) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1712) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1712 {s : ℕ} (hs : 4646 ≤ s) :
    epeakE s 1712 < (1 + (8 / 3) * (2 / 3) ^ 1712) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1712

theorem dc_neg_of_ge_m1712 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1712)) / 16 + G / (64 * 3 ^ 1712))
        + epeakE s 1712)
    (hs : 4646 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1712

theorem threshold_m1713 : epeakE 4648 1713 < (1 + (8 / 3) * (2 / 3) ^ 1713) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4648) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4648) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4648 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1712) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1713) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1714) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1713) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1713 {s : ℕ} (hs : 4648 ≤ s) :
    epeakE s 1713 < (1 + (8 / 3) * (2 / 3) ^ 1713) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1713

theorem dc_neg_of_ge_m1713 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1713)) / 16 + G / (64 * 3 ^ 1713))
        + epeakE s 1713)
    (hs : 4648 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1713

theorem threshold_m1714 : epeakE 4651 1714 < (1 + (8 / 3) * (2 / 3) ^ 1714) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4651) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4651) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4651 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1713) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1714) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1715) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1714) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1714 {s : ℕ} (hs : 4651 ≤ s) :
    epeakE s 1714 < (1 + (8 / 3) * (2 / 3) ^ 1714) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1714

theorem dc_neg_of_ge_m1714 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1714)) / 16 + G / (64 * 3 ^ 1714))
        + epeakE s 1714)
    (hs : 4651 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1714

theorem threshold_m1715 : epeakE 4654 1715 < (1 + (8 / 3) * (2 / 3) ^ 1715) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4654) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4654) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4654 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1714) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1715) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1716) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1715) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1715 {s : ℕ} (hs : 4654 ≤ s) :
    epeakE s 1715 < (1 + (8 / 3) * (2 / 3) ^ 1715) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1715

theorem dc_neg_of_ge_m1715 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1715)) / 16 + G / (64 * 3 ^ 1715))
        + epeakE s 1715)
    (hs : 4654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1715

theorem threshold_m1716 : epeakE 4656 1716 < (1 + (8 / 3) * (2 / 3) ^ 1716) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4656) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4656) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4656 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1715) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1716) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1717) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1716) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1716 {s : ℕ} (hs : 4656 ≤ s) :
    epeakE s 1716 < (1 + (8 / 3) * (2 / 3) ^ 1716) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1716

theorem dc_neg_of_ge_m1716 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1716)) / 16 + G / (64 * 3 ^ 1716))
        + epeakE s 1716)
    (hs : 4656 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1716

theorem threshold_m1717 : epeakE 4659 1717 < (1 + (8 / 3) * (2 / 3) ^ 1717) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4659) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4659) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4659 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1716) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1717) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1718) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1717) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1717 {s : ℕ} (hs : 4659 ≤ s) :
    epeakE s 1717 < (1 + (8 / 3) * (2 / 3) ^ 1717) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1717

theorem dc_neg_of_ge_m1717 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1717)) / 16 + G / (64 * 3 ^ 1717))
        + epeakE s 1717)
    (hs : 4659 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1717

theorem threshold_m1718 : epeakE 4662 1718 < (1 + (8 / 3) * (2 / 3) ^ 1718) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4662) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4662) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4662 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1717) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1718) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1719) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1718) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1718 {s : ℕ} (hs : 4662 ≤ s) :
    epeakE s 1718 < (1 + (8 / 3) * (2 / 3) ^ 1718) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1718

theorem dc_neg_of_ge_m1718 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1718)) / 16 + G / (64 * 3 ^ 1718))
        + epeakE s 1718)
    (hs : 4662 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1718

theorem threshold_m1719 : epeakE 4665 1719 < (1 + (8 / 3) * (2 / 3) ^ 1719) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4665) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4665) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4665 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1718) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1719) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1720) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1719) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1719 {s : ℕ} (hs : 4665 ≤ s) :
    epeakE s 1719 < (1 + (8 / 3) * (2 / 3) ^ 1719) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1719

theorem dc_neg_of_ge_m1719 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1719)) / 16 + G / (64 * 3 ^ 1719))
        + epeakE s 1719)
    (hs : 4665 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1719

end CollatzConjecture.EPeakDcThresholdsExt214
