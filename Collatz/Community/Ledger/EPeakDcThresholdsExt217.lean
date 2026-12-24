import Collatz.Community.Ledger.EPeakDcThresholdsExt200

/- [lean-e] dc sign thresholds m=1736..1743 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt200; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt217

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1736 : epeakE 4711 1736 < (1 + (8 / 3) * (2 / 3) ^ 1736) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4711) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4711) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4711 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1735) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1736) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1737) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1736) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1736 {s : ℕ} (hs : 4711 ≤ s) :
    epeakE s 1736 < (1 + (8 / 3) * (2 / 3) ^ 1736) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1736

theorem dc_neg_of_ge_m1736 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1736)) / 16 + G / (64 * 3 ^ 1736))
        + epeakE s 1736)
    (hs : 4711 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1736

theorem threshold_m1737 : epeakE 4713 1737 < (1 + (8 / 3) * (2 / 3) ^ 1737) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4713) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4713) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4713 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1736) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1737) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1738) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1737) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1737 {s : ℕ} (hs : 4713 ≤ s) :
    epeakE s 1737 < (1 + (8 / 3) * (2 / 3) ^ 1737) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1737

theorem dc_neg_of_ge_m1737 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1737)) / 16 + G / (64 * 3 ^ 1737))
        + epeakE s 1737)
    (hs : 4713 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1737

theorem threshold_m1738 : epeakE 4716 1738 < (1 + (8 / 3) * (2 / 3) ^ 1738) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4716) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4716) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4716 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1737) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1738) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1739) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1738) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1738 {s : ℕ} (hs : 4716 ≤ s) :
    epeakE s 1738 < (1 + (8 / 3) * (2 / 3) ^ 1738) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1738

theorem dc_neg_of_ge_m1738 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1738)) / 16 + G / (64 * 3 ^ 1738))
        + epeakE s 1738)
    (hs : 4716 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1738

theorem threshold_m1739 : epeakE 4719 1739 < (1 + (8 / 3) * (2 / 3) ^ 1739) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4719) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4719) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4719 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1738) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1739) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1740) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1739) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1739 {s : ℕ} (hs : 4719 ≤ s) :
    epeakE s 1739 < (1 + (8 / 3) * (2 / 3) ^ 1739) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1739

theorem dc_neg_of_ge_m1739 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1739)) / 16 + G / (64 * 3 ^ 1739))
        + epeakE s 1739)
    (hs : 4719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1739

theorem threshold_m1740 : epeakE 4721 1740 < (1 + (8 / 3) * (2 / 3) ^ 1740) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4721) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4721) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4721 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1739) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1740) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1741) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1740) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1740 {s : ℕ} (hs : 4721 ≤ s) :
    epeakE s 1740 < (1 + (8 / 3) * (2 / 3) ^ 1740) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1740

theorem dc_neg_of_ge_m1740 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1740)) / 16 + G / (64 * 3 ^ 1740))
        + epeakE s 1740)
    (hs : 4721 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1740

theorem threshold_m1741 : epeakE 4724 1741 < (1 + (8 / 3) * (2 / 3) ^ 1741) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4724) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4724) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4724 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1740) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1741) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1742) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1741) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1741 {s : ℕ} (hs : 4724 ≤ s) :
    epeakE s 1741 < (1 + (8 / 3) * (2 / 3) ^ 1741) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1741

theorem dc_neg_of_ge_m1741 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1741)) / 16 + G / (64 * 3 ^ 1741))
        + epeakE s 1741)
    (hs : 4724 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1741

theorem threshold_m1742 : epeakE 4727 1742 < (1 + (8 / 3) * (2 / 3) ^ 1742) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4727) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4727) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4727 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1741) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1742) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1743) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1742) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1742 {s : ℕ} (hs : 4727 ≤ s) :
    epeakE s 1742 < (1 + (8 / 3) * (2 / 3) ^ 1742) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1742

theorem dc_neg_of_ge_m1742 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1742)) / 16 + G / (64 * 3 ^ 1742))
        + epeakE s 1742)
    (hs : 4727 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1742

theorem threshold_m1743 : epeakE 4730 1743 < (1 + (8 / 3) * (2 / 3) ^ 1743) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4730) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4730) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4730 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1742) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1743) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1744) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1743) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1743 {s : ℕ} (hs : 4730 ≤ s) :
    epeakE s 1743 < (1 + (8 / 3) * (2 / 3) ^ 1743) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1743

theorem dc_neg_of_ge_m1743 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1743)) / 16 + G / (64 * 3 ^ 1743))
        + epeakE s 1743)
    (hs : 4730 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1743

end CollatzConjecture.EPeakDcThresholdsExt217
