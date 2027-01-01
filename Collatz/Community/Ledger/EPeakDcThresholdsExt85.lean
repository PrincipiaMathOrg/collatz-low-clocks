import Collatz.Community.Ledger.EPeakDcThresholdsExt82

/- [lean-e] dc sign thresholds m=680..687 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext83/84 held by tcejvan19, Ext84 land queued/unlanded at claim time, so imports landed Ext82 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt85

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m680 : epeakE 1849 680 < (1 + (8 / 3) * (2 / 3) ^ 680) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1849) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1849) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1849 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 679) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 680) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 681) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 680) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m680 {s : ℕ} (hs : 1849 ≤ s) :
    epeakE s 680 < (1 + (8 / 3) * (2 / 3) ^ 680) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m680

theorem dc_neg_of_ge_m680 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 680)) / 16 + G / (64 * 3 ^ 680))
        + epeakE s 680)
    (hs : 1849 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m680

theorem threshold_m681 : epeakE 1852 681 < (1 + (8 / 3) * (2 / 3) ^ 681) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1852) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1852) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1852 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 680) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 681) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 682) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 681) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m681 {s : ℕ} (hs : 1852 ≤ s) :
    epeakE s 681 < (1 + (8 / 3) * (2 / 3) ^ 681) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m681

theorem dc_neg_of_ge_m681 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 681)) / 16 + G / (64 * 3 ^ 681))
        + epeakE s 681)
    (hs : 1852 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m681

theorem threshold_m682 : epeakE 1855 682 < (1 + (8 / 3) * (2 / 3) ^ 682) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1855) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1855) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1855 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 681) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 682) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 683) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 682) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m682 {s : ℕ} (hs : 1855 ≤ s) :
    epeakE s 682 < (1 + (8 / 3) * (2 / 3) ^ 682) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m682

theorem dc_neg_of_ge_m682 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 682)) / 16 + G / (64 * 3 ^ 682))
        + epeakE s 682)
    (hs : 1855 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m682

theorem threshold_m683 : epeakE 1857 683 < (1 + (8 / 3) * (2 / 3) ^ 683) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1857) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1857) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1857 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 682) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 683) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 684) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 683) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m683 {s : ℕ} (hs : 1857 ≤ s) :
    epeakE s 683 < (1 + (8 / 3) * (2 / 3) ^ 683) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m683

theorem dc_neg_of_ge_m683 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 683)) / 16 + G / (64 * 3 ^ 683))
        + epeakE s 683)
    (hs : 1857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m683

theorem threshold_m684 : epeakE 1860 684 < (1 + (8 / 3) * (2 / 3) ^ 684) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1860) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1860) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1860 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 683) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 684) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 685) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 684) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m684 {s : ℕ} (hs : 1860 ≤ s) :
    epeakE s 684 < (1 + (8 / 3) * (2 / 3) ^ 684) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m684

theorem dc_neg_of_ge_m684 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 684)) / 16 + G / (64 * 3 ^ 684))
        + epeakE s 684)
    (hs : 1860 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m684

theorem threshold_m685 : epeakE 1863 685 < (1 + (8 / 3) * (2 / 3) ^ 685) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1863) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1863) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1863 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 684) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 685) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 686) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 685) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m685 {s : ℕ} (hs : 1863 ≤ s) :
    epeakE s 685 < (1 + (8 / 3) * (2 / 3) ^ 685) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m685

theorem dc_neg_of_ge_m685 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 685)) / 16 + G / (64 * 3 ^ 685))
        + epeakE s 685)
    (hs : 1863 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m685

theorem threshold_m686 : epeakE 1866 686 < (1 + (8 / 3) * (2 / 3) ^ 686) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1866) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1866) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1866 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 685) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 686) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 687) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 686) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m686 {s : ℕ} (hs : 1866 ≤ s) :
    epeakE s 686 < (1 + (8 / 3) * (2 / 3) ^ 686) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m686

theorem dc_neg_of_ge_m686 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 686)) / 16 + G / (64 * 3 ^ 686))
        + epeakE s 686)
    (hs : 1866 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m686

theorem threshold_m687 : epeakE 1868 687 < (1 + (8 / 3) * (2 / 3) ^ 687) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1868) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1868) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1868 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 686) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 687) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 688) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 687) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m687 {s : ℕ} (hs : 1868 ≤ s) :
    epeakE s 687 < (1 + (8 / 3) * (2 / 3) ^ 687) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m687

theorem dc_neg_of_ge_m687 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 687)) / 16 + G / (64 * 3 ^ 687))
        + epeakE s 687)
    (hs : 1868 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m687

end CollatzConjecture.EPeakDcThresholdsExt85
