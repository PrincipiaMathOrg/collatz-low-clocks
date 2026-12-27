import Collatz.Community.Ledger.EPeakDcThresholdsExt82

/- [lean-e] dc sign thresholds m=688..695 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt82; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt86

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m688 : epeakE 1871 688 < (1 + (8 / 3) * (2 / 3) ^ 688) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1871) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1871) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1871 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 687) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 688) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 689) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 688) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m688 {s : ℕ} (hs : 1871 ≤ s) :
    epeakE s 688 < (1 + (8 / 3) * (2 / 3) ^ 688) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m688

theorem dc_neg_of_ge_m688 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 688)) / 16 + G / (64 * 3 ^ 688))
        + epeakE s 688)
    (hs : 1871 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m688

theorem threshold_m689 : epeakE 1874 689 < (1 + (8 / 3) * (2 / 3) ^ 689) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1874) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1874) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1874 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 688) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 689) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 690) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 689) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m689 {s : ℕ} (hs : 1874 ≤ s) :
    epeakE s 689 < (1 + (8 / 3) * (2 / 3) ^ 689) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m689

theorem dc_neg_of_ge_m689 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 689)) / 16 + G / (64 * 3 ^ 689))
        + epeakE s 689)
    (hs : 1874 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m689

theorem threshold_m690 : epeakE 1876 690 < (1 + (8 / 3) * (2 / 3) ^ 690) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1876) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1876) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1876 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 689) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 690) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 691) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 690) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m690 {s : ℕ} (hs : 1876 ≤ s) :
    epeakE s 690 < (1 + (8 / 3) * (2 / 3) ^ 690) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m690

theorem dc_neg_of_ge_m690 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 690)) / 16 + G / (64 * 3 ^ 690))
        + epeakE s 690)
    (hs : 1876 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m690

theorem threshold_m691 : epeakE 1879 691 < (1 + (8 / 3) * (2 / 3) ^ 691) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1879) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1879) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1879 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 690) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 691) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 692) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 691) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m691 {s : ℕ} (hs : 1879 ≤ s) :
    epeakE s 691 < (1 + (8 / 3) * (2 / 3) ^ 691) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m691

theorem dc_neg_of_ge_m691 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 691)) / 16 + G / (64 * 3 ^ 691))
        + epeakE s 691)
    (hs : 1879 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m691

theorem threshold_m692 : epeakE 1882 692 < (1 + (8 / 3) * (2 / 3) ^ 692) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1882) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1882) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1882 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 691) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 692) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 693) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 692) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m692 {s : ℕ} (hs : 1882 ≤ s) :
    epeakE s 692 < (1 + (8 / 3) * (2 / 3) ^ 692) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m692

theorem dc_neg_of_ge_m692 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 692)) / 16 + G / (64 * 3 ^ 692))
        + epeakE s 692)
    (hs : 1882 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m692

theorem threshold_m693 : epeakE 1885 693 < (1 + (8 / 3) * (2 / 3) ^ 693) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1885) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1885) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1885 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 692) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 693) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 694) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 693) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m693 {s : ℕ} (hs : 1885 ≤ s) :
    epeakE s 693 < (1 + (8 / 3) * (2 / 3) ^ 693) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m693

theorem dc_neg_of_ge_m693 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 693)) / 16 + G / (64 * 3 ^ 693))
        + epeakE s 693)
    (hs : 1885 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m693

theorem threshold_m694 : epeakE 1887 694 < (1 + (8 / 3) * (2 / 3) ^ 694) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1887) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1887) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1887 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 693) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 694) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 695) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 694) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m694 {s : ℕ} (hs : 1887 ≤ s) :
    epeakE s 694 < (1 + (8 / 3) * (2 / 3) ^ 694) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m694

theorem dc_neg_of_ge_m694 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 694)) / 16 + G / (64 * 3 ^ 694))
        + epeakE s 694)
    (hs : 1887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m694

theorem threshold_m695 : epeakE 1890 695 < (1 + (8 / 3) * (2 / 3) ^ 695) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1890) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1890) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1890 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 694) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 695) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 696) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 695) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m695 {s : ℕ} (hs : 1890 ≤ s) :
    epeakE s 695 < (1 + (8 / 3) * (2 / 3) ^ 695) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m695

theorem dc_neg_of_ge_m695 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 695)) / 16 + G / (64 * 3 ^ 695))
        + epeakE s 695)
    (hs : 1890 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m695

end CollatzConjecture.EPeakDcThresholdsExt86
