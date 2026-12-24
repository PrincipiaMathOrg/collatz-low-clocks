import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] dc sign thresholds m=752..759 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Proof uses only epeakE + Ext2 lemmas, so this file
imports EPeakDcThresholdsExt2 directly (not Ext93); statements and names follow the
Ext-series template. B-B0/P bounds and fac/dc identification NOT established.
Collatz not proved. -/

set_option maxRecDepth 200000

namespace CollatzConjecture.EPeakDcThresholdsExt94

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m752 : epeakE 2044 752 < (1 + (8 / 3) * (2 / 3) ^ 752) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2044) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2044) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2044 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 751) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 752) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 753) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 752) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m752 {s : ℕ} (hs : 2044 ≤ s) :
    epeakE s 752 < (1 + (8 / 3) * (2 / 3) ^ 752) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m752

theorem dc_neg_of_ge_m752 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 752)) / 16 + G / (64 * 3 ^ 752))
        + epeakE s 752)
    (hs : 2044 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m752

theorem threshold_m753 : epeakE 2047 753 < (1 + (8 / 3) * (2 / 3) ^ 753) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2047) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2047) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2047 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 752) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 753) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 754) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 753) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m753 {s : ℕ} (hs : 2047 ≤ s) :
    epeakE s 753 < (1 + (8 / 3) * (2 / 3) ^ 753) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m753

theorem dc_neg_of_ge_m753 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 753)) / 16 + G / (64 * 3 ^ 753))
        + epeakE s 753)
    (hs : 2047 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m753

theorem threshold_m754 : epeakE 2050 754 < (1 + (8 / 3) * (2 / 3) ^ 754) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2050) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2050) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2050 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 753) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 754) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 755) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 754) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m754 {s : ℕ} (hs : 2050 ≤ s) :
    epeakE s 754 < (1 + (8 / 3) * (2 / 3) ^ 754) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m754

theorem dc_neg_of_ge_m754 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 754)) / 16 + G / (64 * 3 ^ 754))
        + epeakE s 754)
    (hs : 2050 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m754

theorem threshold_m755 : epeakE 2053 755 < (1 + (8 / 3) * (2 / 3) ^ 755) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2053) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2053) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2053 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 754) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 755) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 756) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 755) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m755 {s : ℕ} (hs : 2053 ≤ s) :
    epeakE s 755 < (1 + (8 / 3) * (2 / 3) ^ 755) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m755

theorem dc_neg_of_ge_m755 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 755)) / 16 + G / (64 * 3 ^ 755))
        + epeakE s 755)
    (hs : 2053 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m755

theorem threshold_m756 : epeakE 2055 756 < (1 + (8 / 3) * (2 / 3) ^ 756) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2055) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2055) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2055 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 755) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 756) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 757) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 756) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m756 {s : ℕ} (hs : 2055 ≤ s) :
    epeakE s 756 < (1 + (8 / 3) * (2 / 3) ^ 756) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m756

theorem dc_neg_of_ge_m756 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 756)) / 16 + G / (64 * 3 ^ 756))
        + epeakE s 756)
    (hs : 2055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m756

theorem threshold_m757 : epeakE 2058 757 < (1 + (8 / 3) * (2 / 3) ^ 757) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2058) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2058) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2058 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 756) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 757) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 758) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 757) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m757 {s : ℕ} (hs : 2058 ≤ s) :
    epeakE s 757 < (1 + (8 / 3) * (2 / 3) ^ 757) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m757

theorem dc_neg_of_ge_m757 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 757)) / 16 + G / (64 * 3 ^ 757))
        + epeakE s 757)
    (hs : 2058 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m757

theorem threshold_m758 : epeakE 2061 758 < (1 + (8 / 3) * (2 / 3) ^ 758) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2061) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2061) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2061 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 757) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 758) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 759) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 758) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m758 {s : ℕ} (hs : 2061 ≤ s) :
    epeakE s 758 < (1 + (8 / 3) * (2 / 3) ^ 758) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m758

theorem dc_neg_of_ge_m758 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 758)) / 16 + G / (64 * 3 ^ 758))
        + epeakE s 758)
    (hs : 2061 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m758

theorem threshold_m759 : epeakE 2063 759 < (1 + (8 / 3) * (2 / 3) ^ 759) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2063) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2063) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2063 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 758) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 759) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 760) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 759) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m759 {s : ℕ} (hs : 2063 ≤ s) :
    epeakE s 759 < (1 + (8 / 3) * (2 / 3) ^ 759) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m759

theorem dc_neg_of_ge_m759 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 759)) / 16 + G / (64 * 3 ^ 759))
        + epeakE s 759)
    (hs : 2063 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m759
end CollatzConjecture.EPeakDcThresholdsExt94
