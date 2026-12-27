import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] dc sign thresholds m=736..743 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Proof uses only epeakE + Ext2 lemmas, so this file
imports EPeakDcThresholdsExt2 directly (not Ext91); statements and names follow the
Ext-series template. B-B0/P bounds and fac/dc identification NOT established.
Collatz not proved. -/

set_option maxRecDepth 200000

namespace CollatzConjecture.EPeakDcThresholdsExt92

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m736 : epeakE 2001 736 < (1 + (8 / 3) * (2 / 3) ^ 736) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2001) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2001) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2001 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 735) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 736) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 737) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 736) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m736 {s : ℕ} (hs : 2001 ≤ s) :
    epeakE s 736 < (1 + (8 / 3) * (2 / 3) ^ 736) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m736

theorem dc_neg_of_ge_m736 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 736)) / 16 + G / (64 * 3 ^ 736))
        + epeakE s 736)
    (hs : 2001 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m736

theorem threshold_m737 : epeakE 2004 737 < (1 + (8 / 3) * (2 / 3) ^ 737) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2004) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2004) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2004 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 736) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 737) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 738) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 737) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m737 {s : ℕ} (hs : 2004 ≤ s) :
    epeakE s 737 < (1 + (8 / 3) * (2 / 3) ^ 737) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m737

theorem dc_neg_of_ge_m737 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 737)) / 16 + G / (64 * 3 ^ 737))
        + epeakE s 737)
    (hs : 2004 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m737

theorem threshold_m738 : epeakE 2007 738 < (1 + (8 / 3) * (2 / 3) ^ 738) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2007) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2007) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2007 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 737) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 738) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 739) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 738) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m738 {s : ℕ} (hs : 2007 ≤ s) :
    epeakE s 738 < (1 + (8 / 3) * (2 / 3) ^ 738) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m738

theorem dc_neg_of_ge_m738 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 738)) / 16 + G / (64 * 3 ^ 738))
        + epeakE s 738)
    (hs : 2007 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m738

theorem threshold_m739 : epeakE 2009 739 < (1 + (8 / 3) * (2 / 3) ^ 739) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2009) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2009) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2009 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 738) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 739) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 740) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 739) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m739 {s : ℕ} (hs : 2009 ≤ s) :
    epeakE s 739 < (1 + (8 / 3) * (2 / 3) ^ 739) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m739

theorem dc_neg_of_ge_m739 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 739)) / 16 + G / (64 * 3 ^ 739))
        + epeakE s 739)
    (hs : 2009 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m739

theorem threshold_m740 : epeakE 2012 740 < (1 + (8 / 3) * (2 / 3) ^ 740) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2012) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2012) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2012 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 739) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 740) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 741) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 740) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m740 {s : ℕ} (hs : 2012 ≤ s) :
    epeakE s 740 < (1 + (8 / 3) * (2 / 3) ^ 740) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m740

theorem dc_neg_of_ge_m740 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 740)) / 16 + G / (64 * 3 ^ 740))
        + epeakE s 740)
    (hs : 2012 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m740

theorem threshold_m741 : epeakE 2015 741 < (1 + (8 / 3) * (2 / 3) ^ 741) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2015) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2015) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2015 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 740) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 741) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 742) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 741) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m741 {s : ℕ} (hs : 2015 ≤ s) :
    epeakE s 741 < (1 + (8 / 3) * (2 / 3) ^ 741) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m741

theorem dc_neg_of_ge_m741 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 741)) / 16 + G / (64 * 3 ^ 741))
        + epeakE s 741)
    (hs : 2015 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m741

theorem threshold_m742 : epeakE 2017 742 < (1 + (8 / 3) * (2 / 3) ^ 742) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2017) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2017) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2017 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 741) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 742) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 743) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 742) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m742 {s : ℕ} (hs : 2017 ≤ s) :
    epeakE s 742 < (1 + (8 / 3) * (2 / 3) ^ 742) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m742

theorem dc_neg_of_ge_m742 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 742)) / 16 + G / (64 * 3 ^ 742))
        + epeakE s 742)
    (hs : 2017 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m742

theorem threshold_m743 : epeakE 2020 743 < (1 + (8 / 3) * (2 / 3) ^ 743) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2020) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2020) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2020 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 742) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 743) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 744) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 743) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m743 {s : ℕ} (hs : 2020 ≤ s) :
    epeakE s 743 < (1 + (8 / 3) * (2 / 3) ^ 743) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m743

theorem dc_neg_of_ge_m743 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 743)) / 16 + G / (64 * 3 ^ 743))
        + epeakE s 743)
    (hs : 2020 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m743
end CollatzConjecture.EPeakDcThresholdsExt92
