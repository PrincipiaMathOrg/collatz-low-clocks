import Collatz.Community.Ledger.EPeakDcThresholdsExt99

/- [lean-e] dc sign thresholds m=816..823 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext100/Ext101 held by tcejvan19 unlanded at claim time, imports landed Ext99 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt102

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m816 : epeakE 2218 816 < (1 + (8 / 3) * (2 / 3) ^ 816) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2218) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2218) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2218 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 815) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 816) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 817) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 816) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m816 {s : ℕ} (hs : 2218 ≤ s) :
    epeakE s 816 < (1 + (8 / 3) * (2 / 3) ^ 816) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m816

theorem dc_neg_of_ge_m816 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 816)) / 16 + G / (64 * 3 ^ 816))
        + epeakE s 816)
    (hs : 2218 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m816

theorem threshold_m817 : epeakE 2221 817 < (1 + (8 / 3) * (2 / 3) ^ 817) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2221) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2221) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2221 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 816) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 817) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 818) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 817) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m817 {s : ℕ} (hs : 2221 ≤ s) :
    epeakE s 817 < (1 + (8 / 3) * (2 / 3) ^ 817) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m817

theorem dc_neg_of_ge_m817 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 817)) / 16 + G / (64 * 3 ^ 817))
        + epeakE s 817)
    (hs : 2221 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m817

theorem threshold_m818 : epeakE 2223 818 < (1 + (8 / 3) * (2 / 3) ^ 818) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2223) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2223) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2223 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 817) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 818) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 819) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 818) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m818 {s : ℕ} (hs : 2223 ≤ s) :
    epeakE s 818 < (1 + (8 / 3) * (2 / 3) ^ 818) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m818

theorem dc_neg_of_ge_m818 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 818)) / 16 + G / (64 * 3 ^ 818))
        + epeakE s 818)
    (hs : 2223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m818

theorem threshold_m819 : epeakE 2226 819 < (1 + (8 / 3) * (2 / 3) ^ 819) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2226) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2226) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2226 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 818) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 819) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 820) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 819) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m819 {s : ℕ} (hs : 2226 ≤ s) :
    epeakE s 819 < (1 + (8 / 3) * (2 / 3) ^ 819) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m819

theorem dc_neg_of_ge_m819 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 819)) / 16 + G / (64 * 3 ^ 819))
        + epeakE s 819)
    (hs : 2226 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m819

theorem threshold_m820 : epeakE 2229 820 < (1 + (8 / 3) * (2 / 3) ^ 820) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2229) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2229) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2229 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 819) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 820) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 821) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 820) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m820 {s : ℕ} (hs : 2229 ≤ s) :
    epeakE s 820 < (1 + (8 / 3) * (2 / 3) ^ 820) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m820

theorem dc_neg_of_ge_m820 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 820)) / 16 + G / (64 * 3 ^ 820))
        + epeakE s 820)
    (hs : 2229 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m820

theorem threshold_m821 : epeakE 2231 821 < (1 + (8 / 3) * (2 / 3) ^ 821) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2231) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2231) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2231 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 820) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 821) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 822) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 821) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m821 {s : ℕ} (hs : 2231 ≤ s) :
    epeakE s 821 < (1 + (8 / 3) * (2 / 3) ^ 821) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m821

theorem dc_neg_of_ge_m821 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 821)) / 16 + G / (64 * 3 ^ 821))
        + epeakE s 821)
    (hs : 2231 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m821

theorem threshold_m822 : epeakE 2234 822 < (1 + (8 / 3) * (2 / 3) ^ 822) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2234) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2234) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2234 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 821) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 822) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 823) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 822) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m822 {s : ℕ} (hs : 2234 ≤ s) :
    epeakE s 822 < (1 + (8 / 3) * (2 / 3) ^ 822) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m822

theorem dc_neg_of_ge_m822 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 822)) / 16 + G / (64 * 3 ^ 822))
        + epeakE s 822)
    (hs : 2234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m822

theorem threshold_m823 : epeakE 2237 823 < (1 + (8 / 3) * (2 / 3) ^ 823) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2237) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2237) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2237 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 822) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 823) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 824) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 823) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m823 {s : ℕ} (hs : 2237 ≤ s) :
    epeakE s 823 < (1 + (8 / 3) * (2 / 3) ^ 823) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m823

theorem dc_neg_of_ge_m823 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 823)) / 16 + G / (64 * 3 ^ 823))
        + epeakE s 823)
    (hs : 2237 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m823

end CollatzConjecture.EPeakDcThresholdsExt102
