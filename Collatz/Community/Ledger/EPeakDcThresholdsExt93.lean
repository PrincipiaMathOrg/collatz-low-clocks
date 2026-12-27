import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] dc sign thresholds m=744..751 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Proof uses only epeakE + Ext2 lemmas, so this file
imports EPeakDcThresholdsExt2 directly (not Ext92); statements and names follow the
Ext-series template. B-B0/P bounds and fac/dc identification NOT established.
Collatz not proved. -/

set_option maxRecDepth 200000

namespace CollatzConjecture.EPeakDcThresholdsExt93

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m744 : epeakE 2023 744 < (1 + (8 / 3) * (2 / 3) ^ 744) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2023) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2023) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2023 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 743) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 744) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 745) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 744) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m744 {s : ℕ} (hs : 2023 ≤ s) :
    epeakE s 744 < (1 + (8 / 3) * (2 / 3) ^ 744) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m744

theorem dc_neg_of_ge_m744 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 744)) / 16 + G / (64 * 3 ^ 744))
        + epeakE s 744)
    (hs : 2023 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m744

theorem threshold_m745 : epeakE 2025 745 < (1 + (8 / 3) * (2 / 3) ^ 745) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2025) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2025) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2025 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 744) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 745) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 746) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 745) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m745 {s : ℕ} (hs : 2025 ≤ s) :
    epeakE s 745 < (1 + (8 / 3) * (2 / 3) ^ 745) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m745

theorem dc_neg_of_ge_m745 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 745)) / 16 + G / (64 * 3 ^ 745))
        + epeakE s 745)
    (hs : 2025 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m745

theorem threshold_m746 : epeakE 2028 746 < (1 + (8 / 3) * (2 / 3) ^ 746) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2028) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2028) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2028 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 745) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 746) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 747) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 746) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m746 {s : ℕ} (hs : 2028 ≤ s) :
    epeakE s 746 < (1 + (8 / 3) * (2 / 3) ^ 746) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m746

theorem dc_neg_of_ge_m746 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 746)) / 16 + G / (64 * 3 ^ 746))
        + epeakE s 746)
    (hs : 2028 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m746

theorem threshold_m747 : epeakE 2031 747 < (1 + (8 / 3) * (2 / 3) ^ 747) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2031) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2031) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2031 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 746) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 747) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 748) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 747) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m747 {s : ℕ} (hs : 2031 ≤ s) :
    epeakE s 747 < (1 + (8 / 3) * (2 / 3) ^ 747) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m747

theorem dc_neg_of_ge_m747 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 747)) / 16 + G / (64 * 3 ^ 747))
        + epeakE s 747)
    (hs : 2031 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m747

theorem threshold_m748 : epeakE 2034 748 < (1 + (8 / 3) * (2 / 3) ^ 748) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2034) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2034) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2034 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 747) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 748) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 749) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 748) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m748 {s : ℕ} (hs : 2034 ≤ s) :
    epeakE s 748 < (1 + (8 / 3) * (2 / 3) ^ 748) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m748

theorem dc_neg_of_ge_m748 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 748)) / 16 + G / (64 * 3 ^ 748))
        + epeakE s 748)
    (hs : 2034 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m748

theorem threshold_m749 : epeakE 2036 749 < (1 + (8 / 3) * (2 / 3) ^ 749) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2036) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2036) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2036 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 748) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 749) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 750) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 749) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m749 {s : ℕ} (hs : 2036 ≤ s) :
    epeakE s 749 < (1 + (8 / 3) * (2 / 3) ^ 749) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m749

theorem dc_neg_of_ge_m749 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 749)) / 16 + G / (64 * 3 ^ 749))
        + epeakE s 749)
    (hs : 2036 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m749

theorem threshold_m750 : epeakE 2039 750 < (1 + (8 / 3) * (2 / 3) ^ 750) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2039) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2039) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2039 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 749) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 750) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 751) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 750) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m750 {s : ℕ} (hs : 2039 ≤ s) :
    epeakE s 750 < (1 + (8 / 3) * (2 / 3) ^ 750) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m750

theorem dc_neg_of_ge_m750 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 750)) / 16 + G / (64 * 3 ^ 750))
        + epeakE s 750)
    (hs : 2039 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m750

theorem threshold_m751 : epeakE 2042 751 < (1 + (8 / 3) * (2 / 3) ^ 751) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2042) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2042) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2042 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 750) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 751) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 752) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 751) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m751 {s : ℕ} (hs : 2042 ≤ s) :
    epeakE s 751 < (1 + (8 / 3) * (2 / 3) ^ 751) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m751

theorem dc_neg_of_ge_m751 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 751)) / 16 + G / (64 * 3 ^ 751))
        + epeakE s 751)
    (hs : 2042 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m751
end CollatzConjecture.EPeakDcThresholdsExt93
