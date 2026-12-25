import Collatz.Community.Ledger.EPeakDcThresholdsExt203

/- [lean-e] dc sign thresholds m=1688..1695 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt211

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1688 : epeakE 4581 1688 < (1 + (8 / 3) * (2 / 3) ^ 1688) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4581) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4581) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4581 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1687) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1688) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1689) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1688) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1688 {s : ℕ} (hs : 4581 ≤ s) :
    epeakE s 1688 < (1 + (8 / 3) * (2 / 3) ^ 1688) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1688

theorem dc_neg_of_ge_m1688 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1688)) / 16 + G / (64 * 3 ^ 1688))
        + epeakE s 1688)
    (hs : 4581 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1688

theorem threshold_m1689 : epeakE 4583 1689 < (1 + (8 / 3) * (2 / 3) ^ 1689) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4583) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4583) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4583 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1688) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1689) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1690) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1689) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1689 {s : ℕ} (hs : 4583 ≤ s) :
    epeakE s 1689 < (1 + (8 / 3) * (2 / 3) ^ 1689) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1689

theorem dc_neg_of_ge_m1689 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1689)) / 16 + G / (64 * 3 ^ 1689))
        + epeakE s 1689)
    (hs : 4583 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1689

theorem threshold_m1690 : epeakE 4586 1690 < (1 + (8 / 3) * (2 / 3) ^ 1690) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4586) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4586) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4586 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1689) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1690) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1691) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1690) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1690 {s : ℕ} (hs : 4586 ≤ s) :
    epeakE s 1690 < (1 + (8 / 3) * (2 / 3) ^ 1690) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1690

theorem dc_neg_of_ge_m1690 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1690)) / 16 + G / (64 * 3 ^ 1690))
        + epeakE s 1690)
    (hs : 4586 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1690

theorem threshold_m1691 : epeakE 4589 1691 < (1 + (8 / 3) * (2 / 3) ^ 1691) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4589) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4589) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4589 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1690) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1691) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1692) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1691) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1691 {s : ℕ} (hs : 4589 ≤ s) :
    epeakE s 1691 < (1 + (8 / 3) * (2 / 3) ^ 1691) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1691

theorem dc_neg_of_ge_m1691 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1691)) / 16 + G / (64 * 3 ^ 1691))
        + epeakE s 1691)
    (hs : 4589 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1691

theorem threshold_m1692 : epeakE 4591 1692 < (1 + (8 / 3) * (2 / 3) ^ 1692) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4591) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4591) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4591 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1691) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1692) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1693) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1692) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1692 {s : ℕ} (hs : 4591 ≤ s) :
    epeakE s 1692 < (1 + (8 / 3) * (2 / 3) ^ 1692) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1692

theorem dc_neg_of_ge_m1692 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1692)) / 16 + G / (64 * 3 ^ 1692))
        + epeakE s 1692)
    (hs : 4591 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1692

theorem threshold_m1693 : epeakE 4594 1693 < (1 + (8 / 3) * (2 / 3) ^ 1693) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4594) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4594) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4594 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1692) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1693) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1694) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1693) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1693 {s : ℕ} (hs : 4594 ≤ s) :
    epeakE s 1693 < (1 + (8 / 3) * (2 / 3) ^ 1693) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1693

theorem dc_neg_of_ge_m1693 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1693)) / 16 + G / (64 * 3 ^ 1693))
        + epeakE s 1693)
    (hs : 4594 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1693

theorem threshold_m1694 : epeakE 4597 1694 < (1 + (8 / 3) * (2 / 3) ^ 1694) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4597) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4597) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4597 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1693) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1694) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1695) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1694) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1694 {s : ℕ} (hs : 4597 ≤ s) :
    epeakE s 1694 < (1 + (8 / 3) * (2 / 3) ^ 1694) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1694

theorem dc_neg_of_ge_m1694 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1694)) / 16 + G / (64 * 3 ^ 1694))
        + epeakE s 1694)
    (hs : 4597 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1694

theorem threshold_m1695 : epeakE 4600 1695 < (1 + (8 / 3) * (2 / 3) ^ 1695) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4600) = ((108 / 125 : ℝ) ^ 128) ^ 35 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4600) = ((2 / 3 : ℝ) ^ 128) ^ 35 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4600 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1694) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1695) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1696) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1695) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1695 {s : ℕ} (hs : 4600 ≤ s) :
    epeakE s 1695 < (1 + (8 / 3) * (2 / 3) ^ 1695) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1695

theorem dc_neg_of_ge_m1695 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1695)) / 16 + G / (64 * 3 ^ 1695))
        + epeakE s 1695)
    (hs : 4600 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1695

end CollatzConjecture.EPeakDcThresholdsExt211
