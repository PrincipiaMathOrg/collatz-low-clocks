import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] dc sign thresholds m=760..767 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Proof uses only epeakE + Ext2 lemmas, so this file
imports EPeakDcThresholdsExt2 directly (not Ext94); statements and names follow the
Ext-series template. B-B0/P bounds and fac/dc identification NOT established.
Collatz not proved. -/

set_option maxRecDepth 200000

namespace CollatzConjecture.EPeakDcThresholdsExt95

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m760 : epeakE 2066 760 < (1 + (8 / 3) * (2 / 3) ^ 760) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2066) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2066) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2066 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 759) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 760) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 761) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 760) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m760 {s : ℕ} (hs : 2066 ≤ s) :
    epeakE s 760 < (1 + (8 / 3) * (2 / 3) ^ 760) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m760

theorem dc_neg_of_ge_m760 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 760)) / 16 + G / (64 * 3 ^ 760))
        + epeakE s 760)
    (hs : 2066 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m760

theorem threshold_m761 : epeakE 2069 761 < (1 + (8 / 3) * (2 / 3) ^ 761) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2069) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2069) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2069 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 760) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 761) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 762) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 761) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m761 {s : ℕ} (hs : 2069 ≤ s) :
    epeakE s 761 < (1 + (8 / 3) * (2 / 3) ^ 761) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m761

theorem dc_neg_of_ge_m761 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 761)) / 16 + G / (64 * 3 ^ 761))
        + epeakE s 761)
    (hs : 2069 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m761

theorem threshold_m762 : epeakE 2072 762 < (1 + (8 / 3) * (2 / 3) ^ 762) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2072) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2072) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2072 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 761) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 762) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 763) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 762) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m762 {s : ℕ} (hs : 2072 ≤ s) :
    epeakE s 762 < (1 + (8 / 3) * (2 / 3) ^ 762) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m762

theorem dc_neg_of_ge_m762 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 762)) / 16 + G / (64 * 3 ^ 762))
        + epeakE s 762)
    (hs : 2072 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m762

theorem threshold_m763 : epeakE 2074 763 < (1 + (8 / 3) * (2 / 3) ^ 763) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2074) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2074) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2074 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 762) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 763) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 764) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 763) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m763 {s : ℕ} (hs : 2074 ≤ s) :
    epeakE s 763 < (1 + (8 / 3) * (2 / 3) ^ 763) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m763

theorem dc_neg_of_ge_m763 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 763)) / 16 + G / (64 * 3 ^ 763))
        + epeakE s 763)
    (hs : 2074 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m763

theorem threshold_m764 : epeakE 2077 764 < (1 + (8 / 3) * (2 / 3) ^ 764) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2077) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2077) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2077 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 763) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 764) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 765) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 764) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m764 {s : ℕ} (hs : 2077 ≤ s) :
    epeakE s 764 < (1 + (8 / 3) * (2 / 3) ^ 764) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m764

theorem dc_neg_of_ge_m764 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 764)) / 16 + G / (64 * 3 ^ 764))
        + epeakE s 764)
    (hs : 2077 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m764

theorem threshold_m765 : epeakE 2080 765 < (1 + (8 / 3) * (2 / 3) ^ 765) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2080) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2080) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2080 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 764) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 765) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 766) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 765) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m765 {s : ℕ} (hs : 2080 ≤ s) :
    epeakE s 765 < (1 + (8 / 3) * (2 / 3) ^ 765) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m765

theorem dc_neg_of_ge_m765 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 765)) / 16 + G / (64 * 3 ^ 765))
        + epeakE s 765)
    (hs : 2080 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m765

theorem threshold_m766 : epeakE 2082 766 < (1 + (8 / 3) * (2 / 3) ^ 766) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2082) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2082) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2082 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 765) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 766) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 767) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 766) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m766 {s : ℕ} (hs : 2082 ≤ s) :
    epeakE s 766 < (1 + (8 / 3) * (2 / 3) ^ 766) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m766

theorem dc_neg_of_ge_m766 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 766)) / 16 + G / (64 * 3 ^ 766))
        + epeakE s 766)
    (hs : 2082 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m766

theorem threshold_m767 : epeakE 2085 767 < (1 + (8 / 3) * (2 / 3) ^ 767) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2085) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2085) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2085 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 766) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 767) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 768) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 767) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m767 {s : ℕ} (hs : 2085 ≤ s) :
    epeakE s 767 < (1 + (8 / 3) * (2 / 3) ^ 767) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m767

theorem dc_neg_of_ge_m767 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 767)) / 16 + G / (64 * 3 ^ 767))
        + epeakE s 767)
    (hs : 2085 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m767
end CollatzConjecture.EPeakDcThresholdsExt95
