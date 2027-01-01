import Collatz.Community.Ledger.EPeakDcThresholdsExt214

/- [lean-e] dc sign thresholds m=1792..1799 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt214; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt224

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1792 : epeakE 4862 1792 < (1 + (8 / 3) * (2 / 3) ^ 1792) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4862) = ((108 / 125 : ℝ) ^ 128) ^ 37 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4862) = ((2 / 3 : ℝ) ^ 128) ^ 37 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4862 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1791) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1792) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1793) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1792) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1792 {s : ℕ} (hs : 4862 ≤ s) :
    epeakE s 1792 < (1 + (8 / 3) * (2 / 3) ^ 1792) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1792

theorem dc_neg_of_ge_m1792 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1792)) / 16 + G / (64 * 3 ^ 1792))
        + epeakE s 1792)
    (hs : 4862 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1792

theorem threshold_m1793 : epeakE 4865 1793 < (1 + (8 / 3) * (2 / 3) ^ 1793) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4865) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4865) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4865 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1792) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1793) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1794) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1793) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1793 {s : ℕ} (hs : 4865 ≤ s) :
    epeakE s 1793 < (1 + (8 / 3) * (2 / 3) ^ 1793) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1793

theorem dc_neg_of_ge_m1793 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1793)) / 16 + G / (64 * 3 ^ 1793))
        + epeakE s 1793)
    (hs : 4865 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1793

theorem threshold_m1794 : epeakE 4868 1794 < (1 + (8 / 3) * (2 / 3) ^ 1794) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4868) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4868) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4868 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1793) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1794) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1795) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1794) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1794 {s : ℕ} (hs : 4868 ≤ s) :
    epeakE s 1794 < (1 + (8 / 3) * (2 / 3) ^ 1794) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1794

theorem dc_neg_of_ge_m1794 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1794)) / 16 + G / (64 * 3 ^ 1794))
        + epeakE s 1794)
    (hs : 4868 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1794

theorem threshold_m1795 : epeakE 4870 1795 < (1 + (8 / 3) * (2 / 3) ^ 1795) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4870) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4870) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4870 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1794) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1795) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1796) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1795) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1795 {s : ℕ} (hs : 4870 ≤ s) :
    epeakE s 1795 < (1 + (8 / 3) * (2 / 3) ^ 1795) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1795

theorem dc_neg_of_ge_m1795 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1795)) / 16 + G / (64 * 3 ^ 1795))
        + epeakE s 1795)
    (hs : 4870 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1795

theorem threshold_m1796 : epeakE 4873 1796 < (1 + (8 / 3) * (2 / 3) ^ 1796) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4873) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4873) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4873 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1795) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1796) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1797) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1796) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1796 {s : ℕ} (hs : 4873 ≤ s) :
    epeakE s 1796 < (1 + (8 / 3) * (2 / 3) ^ 1796) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1796

theorem dc_neg_of_ge_m1796 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1796)) / 16 + G / (64 * 3 ^ 1796))
        + epeakE s 1796)
    (hs : 4873 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1796

theorem threshold_m1797 : epeakE 4876 1797 < (1 + (8 / 3) * (2 / 3) ^ 1797) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4876) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4876) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4876 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1796) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1797) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1798) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1797) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1797 {s : ℕ} (hs : 4876 ≤ s) :
    epeakE s 1797 < (1 + (8 / 3) * (2 / 3) ^ 1797) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1797

theorem dc_neg_of_ge_m1797 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1797)) / 16 + G / (64 * 3 ^ 1797))
        + epeakE s 1797)
    (hs : 4876 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1797

theorem threshold_m1798 : epeakE 4879 1798 < (1 + (8 / 3) * (2 / 3) ^ 1798) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4879) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4879) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4879 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1797) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1798) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1799) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1798) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1798 {s : ℕ} (hs : 4879 ≤ s) :
    epeakE s 1798 < (1 + (8 / 3) * (2 / 3) ^ 1798) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1798

theorem dc_neg_of_ge_m1798 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1798)) / 16 + G / (64 * 3 ^ 1798))
        + epeakE s 1798)
    (hs : 4879 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1798

theorem threshold_m1799 : epeakE 4881 1799 < (1 + (8 / 3) * (2 / 3) ^ 1799) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4881) = ((108 / 125 : ℝ) ^ 128) ^ 38 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4881) = ((2 / 3 : ℝ) ^ 128) ^ 38 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4881 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1798) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1799) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1800) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1799) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1799 {s : ℕ} (hs : 4881 ≤ s) :
    epeakE s 1799 < (1 + (8 / 3) * (2 / 3) ^ 1799) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1799

theorem dc_neg_of_ge_m1799 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1799)) / 16 + G / (64 * 3 ^ 1799))
        + epeakE s 1799)
    (hs : 4881 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1799

end CollatzConjecture.EPeakDcThresholdsExt224
