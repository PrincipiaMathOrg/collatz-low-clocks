import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] dc sign thresholds m=728..735 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Proof uses only epeakE + Ext2 lemmas, so this file
imports EPeakDcThresholdsExt2 directly (not Ext90); statements and names follow the
Ext-series template. B-B0/P bounds and fac/dc identification NOT established.
Collatz not proved. -/

set_option maxRecDepth 200000

namespace CollatzConjecture.EPeakDcThresholdsExt91

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m728 : epeakE 1979 728 < (1 + (8 / 3) * (2 / 3) ^ 728) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1979) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1979) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1979 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 727) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 728) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 729) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 728) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m728 {s : ℕ} (hs : 1979 ≤ s) :
    epeakE s 728 < (1 + (8 / 3) * (2 / 3) ^ 728) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m728

theorem dc_neg_of_ge_m728 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 728)) / 16 + G / (64 * 3 ^ 728))
        + epeakE s 728)
    (hs : 1979 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m728

theorem threshold_m729 : epeakE 1982 729 < (1 + (8 / 3) * (2 / 3) ^ 729) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1982) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1982) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1982 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 728) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 729) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 730) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 729) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m729 {s : ℕ} (hs : 1982 ≤ s) :
    epeakE s 729 < (1 + (8 / 3) * (2 / 3) ^ 729) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m729

theorem dc_neg_of_ge_m729 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 729)) / 16 + G / (64 * 3 ^ 729))
        + epeakE s 729)
    (hs : 1982 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m729

theorem threshold_m730 : epeakE 1985 730 < (1 + (8 / 3) * (2 / 3) ^ 730) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1985) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1985) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1985 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 729) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 730) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 731) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 730) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m730 {s : ℕ} (hs : 1985 ≤ s) :
    epeakE s 730 < (1 + (8 / 3) * (2 / 3) ^ 730) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m730

theorem dc_neg_of_ge_m730 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 730)) / 16 + G / (64 * 3 ^ 730))
        + epeakE s 730)
    (hs : 1985 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m730

theorem threshold_m731 : epeakE 1988 731 < (1 + (8 / 3) * (2 / 3) ^ 731) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1988) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1988) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1988 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 730) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 731) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 732) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 731) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m731 {s : ℕ} (hs : 1988 ≤ s) :
    epeakE s 731 < (1 + (8 / 3) * (2 / 3) ^ 731) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m731

theorem dc_neg_of_ge_m731 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 731)) / 16 + G / (64 * 3 ^ 731))
        + epeakE s 731)
    (hs : 1988 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m731

theorem threshold_m732 : epeakE 1990 732 < (1 + (8 / 3) * (2 / 3) ^ 732) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1990) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1990) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1990 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 731) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 732) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 733) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 732) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m732 {s : ℕ} (hs : 1990 ≤ s) :
    epeakE s 732 < (1 + (8 / 3) * (2 / 3) ^ 732) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m732

theorem dc_neg_of_ge_m732 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 732)) / 16 + G / (64 * 3 ^ 732))
        + epeakE s 732)
    (hs : 1990 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m732

theorem threshold_m733 : epeakE 1993 733 < (1 + (8 / 3) * (2 / 3) ^ 733) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1993) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1993) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1993 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 732) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 733) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 734) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 733) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m733 {s : ℕ} (hs : 1993 ≤ s) :
    epeakE s 733 < (1 + (8 / 3) * (2 / 3) ^ 733) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m733

theorem dc_neg_of_ge_m733 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 733)) / 16 + G / (64 * 3 ^ 733))
        + epeakE s 733)
    (hs : 1993 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m733

theorem threshold_m734 : epeakE 1996 734 < (1 + (8 / 3) * (2 / 3) ^ 734) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1996) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1996) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1996 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 733) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 734) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 735) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 734) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m734 {s : ℕ} (hs : 1996 ≤ s) :
    epeakE s 734 < (1 + (8 / 3) * (2 / 3) ^ 734) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m734

theorem dc_neg_of_ge_m734 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 734)) / 16 + G / (64 * 3 ^ 734))
        + epeakE s 734)
    (hs : 1996 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m734

theorem threshold_m735 : epeakE 1998 735 < (1 + (8 / 3) * (2 / 3) ^ 735) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1998) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1998) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1998 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 734) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 735) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 736) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 735) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m735 {s : ℕ} (hs : 1998 ≤ s) :
    epeakE s 735 < (1 + (8 / 3) * (2 / 3) ^ 735) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m735

theorem dc_neg_of_ge_m735 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 735)) / 16 + G / (64 * 3 ^ 735))
        + epeakE s 735)
    (hs : 1998 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m735
end CollatzConjecture.EPeakDcThresholdsExt91
