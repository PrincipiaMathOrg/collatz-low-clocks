import Collatz.Community.Ledger.EPeakDcThresholdsExt77

/- [lean-e] dc sign thresholds m=632..639 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext78 held by tcejvan19/unlanded at claim time, so imports landed Ext77 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt79

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m632 : epeakE 1719 632 < (1 + (8 / 3) * (2 / 3) ^ 632) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1719) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1719) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1719 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 631) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 632) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 633) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 632) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m632 {s : ℕ} (hs : 1719 ≤ s) :
    epeakE s 632 < (1 + (8 / 3) * (2 / 3) ^ 632) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m632

theorem dc_neg_of_ge_m632 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 632)) / 16 + G / (64 * 3 ^ 632))
        + epeakE s 632)
    (hs : 1719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m632

theorem threshold_m633 : epeakE 1722 633 < (1 + (8 / 3) * (2 / 3) ^ 633) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1722) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1722) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1722 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 632) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 633) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 634) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 633) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m633 {s : ℕ} (hs : 1722 ≤ s) :
    epeakE s 633 < (1 + (8 / 3) * (2 / 3) ^ 633) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m633

theorem dc_neg_of_ge_m633 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 633)) / 16 + G / (64 * 3 ^ 633))
        + epeakE s 633)
    (hs : 1722 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m633

theorem threshold_m634 : epeakE 1725 634 < (1 + (8 / 3) * (2 / 3) ^ 634) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1725) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1725) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1725 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 633) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 634) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 635) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 634) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m634 {s : ℕ} (hs : 1725 ≤ s) :
    epeakE s 634 < (1 + (8 / 3) * (2 / 3) ^ 634) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m634

theorem dc_neg_of_ge_m634 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 634)) / 16 + G / (64 * 3 ^ 634))
        + epeakE s 634)
    (hs : 1725 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m634

theorem threshold_m635 : epeakE 1727 635 < (1 + (8 / 3) * (2 / 3) ^ 635) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1727) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1727) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1727 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 634) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 635) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 636) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 635) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m635 {s : ℕ} (hs : 1727 ≤ s) :
    epeakE s 635 < (1 + (8 / 3) * (2 / 3) ^ 635) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m635

theorem dc_neg_of_ge_m635 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 635)) / 16 + G / (64 * 3 ^ 635))
        + epeakE s 635)
    (hs : 1727 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m635

theorem threshold_m636 : epeakE 1730 636 < (1 + (8 / 3) * (2 / 3) ^ 636) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1730) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1730) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1730 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 635) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 636) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 637) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 636) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m636 {s : ℕ} (hs : 1730 ≤ s) :
    epeakE s 636 < (1 + (8 / 3) * (2 / 3) ^ 636) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m636

theorem dc_neg_of_ge_m636 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 636)) / 16 + G / (64 * 3 ^ 636))
        + epeakE s 636)
    (hs : 1730 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m636

theorem threshold_m637 : epeakE 1733 637 < (1 + (8 / 3) * (2 / 3) ^ 637) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1733) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1733) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1733 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 636) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 637) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 638) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 637) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m637 {s : ℕ} (hs : 1733 ≤ s) :
    epeakE s 637 < (1 + (8 / 3) * (2 / 3) ^ 637) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m637

theorem dc_neg_of_ge_m637 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 637)) / 16 + G / (64 * 3 ^ 637))
        + epeakE s 637)
    (hs : 1733 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m637

theorem threshold_m638 : epeakE 1736 638 < (1 + (8 / 3) * (2 / 3) ^ 638) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1736) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1736) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1736 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 637) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 638) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 639) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 638) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m638 {s : ℕ} (hs : 1736 ≤ s) :
    epeakE s 638 < (1 + (8 / 3) * (2 / 3) ^ 638) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m638

theorem dc_neg_of_ge_m638 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 638)) / 16 + G / (64 * 3 ^ 638))
        + epeakE s 638)
    (hs : 1736 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m638

theorem threshold_m639 : epeakE 1738 639 < (1 + (8 / 3) * (2 / 3) ^ 639) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1738) = ((108 / 125 : ℝ) ^ 128) ^ 13 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1738) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1738 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 638) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 639) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 640) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 639) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m639 {s : ℕ} (hs : 1738 ≤ s) :
    epeakE s 639 < (1 + (8 / 3) * (2 / 3) ^ 639) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m639

theorem dc_neg_of_ge_m639 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 639)) / 16 + G / (64 * 3 ^ 639))
        + epeakE s 639)
    (hs : 1738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m639

end CollatzConjecture.EPeakDcThresholdsExt79
